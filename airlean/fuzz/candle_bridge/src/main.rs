use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine;
use candle_core::{DType, Device, Tensor};
use candle_nn::ops as nn_ops;
use half::{bf16, f16};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};

#[derive(Deserialize)]
struct TensorIn {
    dtype: String,
    shape: Vec<usize>,
    device: String,
    #[serde(default)]
    views: Vec<Value>,
    data_b64: String,
}

#[derive(Deserialize)]
struct Request {
    op: String,
    inputs: Vec<TensorIn>,
    #[serde(default)]
    attrs: Value,
}

#[derive(Serialize)]
struct TensorOut {
    dtype: String,
    shape: Vec<usize>,
    device: String,
    data_b64: String,
}

fn parse_dtype(s: &str) -> Result<DType, String> {
    match s {
        "f32" => Ok(DType::F32),
        "f16" => Ok(DType::F16),
        "bf16" => Ok(DType::BF16),
        "f64" => Ok(DType::F64),
        "u8" => Ok(DType::U8),
        "u32" => Ok(DType::U32),
        "i64" => Ok(DType::I64),
        _ => Err(format!("unsupported dtype: {s}")),
    }
}

fn dtype_str(d: DType) -> &'static str {
    match d {
        DType::F32 => "f32",
        DType::F16 => "f16",
        DType::BF16 => "bf16",
        DType::F64 => "f64",
        DType::U8 => "u8",
        DType::U32 => "u32",
        DType::I64 => "i64",
    }
}

fn decode_tensor(t: &TensorIn, metal: Option<&Device>) -> Result<Tensor, String> {
    let raw = B64.decode(&t.data_b64).map_err(|e| e.to_string())?;
    let dt = parse_dtype(&t.dtype)?;
    let dev = match t.device.as_str() {
        "metal" => metal
            .ok_or_else(|| "metal device unavailable".to_string())?
            .clone(),
        _ => Device::Cpu,
    };
    let shape = t.shape.as_slice();
    let mut tensor = match dt {
        DType::F32 => {
            let v: Vec<f32> = raw
                .chunks_exact(4)
                .map(|c| f32::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
        DType::F16 => {
            let v: Vec<f16> = raw
                .chunks_exact(2)
                .map(|c| f16::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
        DType::BF16 => {
            let v: Vec<bf16> = raw
                .chunks_exact(2)
                .map(|c| bf16::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
        DType::F64 => {
            let v: Vec<f64> = raw
                .chunks_exact(8)
                .map(|c| f64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
        DType::U8 => Tensor::from_vec(raw, shape, &dev),
        DType::U32 => {
            let v: Vec<u32> = raw
                .chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
        DType::I64 => {
            let v: Vec<i64> = raw
                .chunks_exact(8)
                .map(|c| i64::from_le_bytes(c.try_into().unwrap()))
                .collect();
            Tensor::from_vec(v, shape, &dev)
        }
    }
    .map_err(|e| e.to_string())?;

    for view in &t.views {
        let arr = view.as_array().ok_or("view must be an array")?;
        let kind = arr
            .first()
            .and_then(|v| v.as_str())
            .ok_or("view missing op name")?;
        tensor = match kind {
            "transpose" => {
                let perm: Vec<usize> = arr
                    .get(1)
                    .and_then(|v| v.as_array())
                    .ok_or("transpose perm")?
                    .iter()
                    .filter_map(|x| x.as_u64().map(|u| u as usize))
                    .collect();
                tensor.permute(perm).map_err(|e| e.to_string())?
            }
            "narrow" => {
                let dim = arr.get(1).and_then(|v| v.as_u64()).ok_or("narrow dim")? as usize;
                let start = arr.get(2).and_then(|v| v.as_u64()).ok_or("narrow start")? as usize;
                let len = arr.get(3).and_then(|v| v.as_u64()).ok_or("narrow len")? as usize;
                tensor.narrow(dim, start, len).map_err(|e| e.to_string())?
            }
            "reshape" => {
                let shp: Vec<usize> = arr
                    .get(1)
                    .and_then(|v| v.as_array())
                    .ok_or("reshape shape")?
                    .iter()
                    .filter_map(|x| x.as_u64().map(|u| u as usize))
                    .collect();
                tensor.reshape(shp).map_err(|e| e.to_string())?
            }
            "broadcast" => {
                let shp: Vec<usize> = arr
                    .get(1)
                    .and_then(|v| v.as_array())
                    .ok_or("broadcast shape")?
                    .iter()
                    .filter_map(|x| x.as_u64().map(|u| u as usize))
                    .collect();
                tensor.broadcast_as(shp).map_err(|e| e.to_string())?
            }
            "contiguous" => tensor.contiguous().map_err(|e| e.to_string())?,
            other => return Err(format!("unsupported view op: {other}")),
        };
    }
    Ok(tensor)
}

fn encode_tensor(t: &Tensor, dev_name: &str) -> Result<TensorOut, String> {
    let dt = t.dtype();
    let shape = t.dims().to_vec();
    let flat = t
        .to_device(&Device::Cpu)
        .and_then(|c| c.contiguous())
        .and_then(|c| c.flatten_all())
        .map_err(|e| e.to_string())?;
    let mut raw = Vec::new();
    match dt {
        DType::F32 => {
            for x in flat.to_vec1::<f32>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
        DType::F16 => {
            for x in flat.to_vec1::<f16>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
        DType::BF16 => {
            for x in flat.to_vec1::<bf16>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
        DType::F64 => {
            for x in flat.to_vec1::<f64>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
        DType::U8 => raw = flat.to_vec1::<u8>().map_err(|e| e.to_string())?,
        DType::U32 => {
            for x in flat.to_vec1::<u32>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
        DType::I64 => {
            for x in flat.to_vec1::<i64>().map_err(|e| e.to_string())? {
                raw.extend_from_slice(&x.to_le_bytes());
            }
        }
    }
    Ok(TensorOut {
        dtype: dtype_str(dt).to_string(),
        shape,
        device: dev_name.to_string(),
        data_b64: B64.encode(raw),
    })
}

fn axis_attr(attrs: &Value, rank: usize, default_last: bool) -> usize {
    let raw = attrs
        .get("axis")
        .or_else(|| attrs.get("dim"))
        .and_then(|v| v.as_i64())
        .unwrap_or(if default_last { -1 } else { 0 });
    if raw < 0 {
        (rank as i64 + raw).max(0) as usize
    } else {
        (raw as usize).min(rank.saturating_sub(1))
    }
}

fn eval_request(req: Request, metal: Option<&Device>) -> Result<TensorOut, String> {
    let dev_name = req
        .inputs
        .first()
        .map(|i| i.device.as_str())
        .unwrap_or("cpu")
        .to_string();
    let xs: Vec<Tensor> = req
        .inputs
        .iter()
        .map(|t| decode_tensor(t, metal))
        .collect::<Result<_, _>>()?;
    let attrs = &req.attrs;
    let out: Tensor = match req.op.as_str() {
        "neg" => xs[0].neg(),
        "abs" => xs[0].abs(),
        "exp" => xs[0].exp(),
        "log" => xs[0].log(),
        "sqrt" => xs[0].sqrt(),
        "sqr" => xs[0].sqr(),
        "sin" => xs[0].sin(),
        "cos" => xs[0].cos(),
        "tanh" => xs[0].tanh(),
        "erf" => xs[0].erf(),
        "gelu" => xs[0].gelu_erf(),
        "silu" => xs[0].silu(),
        "relu" => xs[0].relu(),
        "floor" => xs[0].floor(),
        "ceil" => xs[0].ceil(),
        "round" => xs[0].round(),
        "recip" => xs[0].recip(),
        "add" => xs[0].broadcast_add(&xs[1]),
        "sub" => xs[0].broadcast_sub(&xs[1]),
        "mul" => xs[0].broadcast_mul(&xs[1]),
        "div" => xs[0].broadcast_div(&xs[1]),
        "maximum" => xs[0].broadcast_maximum(&xs[1]),
        "minimum" => xs[0].broadcast_minimum(&xs[1]),
        "powf" => {
            let p = attrs.get("p").and_then(|v| v.as_f64()).unwrap_or(2.0);
            xs[0].powf(p)
        }
        "sum" => {
            let ax = axis_attr(attrs, xs[0].rank(), true);
            if attrs.get("keepdim").and_then(|v| v.as_bool()).unwrap_or(false) {
                xs[0].sum_keepdim(ax)
            } else {
                xs[0].sum(ax)
            }
        }
        "mean" => {
            let ax = axis_attr(attrs, xs[0].rank(), true);
            if attrs.get("keepdim").and_then(|v| v.as_bool()).unwrap_or(false) {
                xs[0].mean_keepdim(ax)
            } else {
                xs[0].mean(ax)
            }
        }
        "max" => xs[0].max(axis_attr(attrs, xs[0].rank(), true)),
        "min" => xs[0].min(axis_attr(attrs, xs[0].rank(), true)),
        "argmax" => xs[0].argmax(axis_attr(attrs, xs[0].rank(), true)),
        "argmin" => xs[0].argmin(axis_attr(attrs, xs[0].rank(), true)),
        "softmax" => nn_ops::softmax(&xs[0], axis_attr(attrs, xs[0].rank(), true)),
        "log_softmax" => nn_ops::log_softmax(&xs[0], axis_attr(attrs, xs[0].rank(), true)),
        "matmul" => xs[0].matmul(&xs[1]),
        "broadcast_matmul" => xs[0].broadcast_matmul(&xs[1]),
        "sdpa" => {
            let q = &xs[0];
            let k = &xs[1];
            let v = &xs[2];
            let d = *q.dims().last().unwrap_or(&1) as f64;
            let scale = attrs.get("scale").and_then(|x| x.as_f64()).unwrap_or(1.0 / d.sqrt());
            let causal = attrs.get("causal").and_then(|x| x.as_bool()).unwrap_or(false);
            let kt = k.transpose(q.rank() - 2, q.rank() - 1).map_err(|e| e.to_string())?;
            let qk = q.matmul(&kt).map_err(|e| e.to_string())?;
            let scores = (qk * scale).map_err(|e| e.to_string())?;
            let scores = if causal {
                let s = scores.dims()[scores.rank() - 1];
                let mut mask_vals = vec![0.0f32; s * s];
                for i in 0..s {
                    for j in (i + 1)..s {
                        mask_vals[i * s + j] = f32::NEG_INFINITY;
                    }
                }
                let mask = Tensor::from_vec(mask_vals, (1, 1, s, s), scores.device())
                    .and_then(|m| m.to_dtype(scores.dtype()))
                    .map_err(|e| e.to_string())?;
                scores.broadcast_add(&mask).map_err(|e| e.to_string())?
            } else {
                scores
            };
            let probs = nn_ops::softmax_last_dim(&scores).map_err(|e| e.to_string())?;
            probs.matmul(v)
        }
        "layer_norm" => {
            let eps = attrs.get("eps").and_then(|v| v.as_f64()).unwrap_or(1e-5) as f32;
            if let Some(bias) = xs.get(2) {
                nn_ops::layer_norm(&xs[0], &xs[1], bias, eps)
            } else {
                let zeros = xs[1].zeros_like().map_err(|e| e.to_string())?;
                nn_ops::layer_norm(&xs[0], &xs[1], &zeros, eps)
            }
        }
        "rms_norm" => {
            let eps = attrs.get("eps").and_then(|v| v.as_f64()).unwrap_or(1e-5) as f32;
            nn_ops::rms_norm(&xs[0], &xs[1], eps)
        }
        "cat" => {
            let ax = axis_attr(attrs, xs[0].rank(), false);
            let refs: Vec<&Tensor> = xs.iter().collect();
            Tensor::cat(&refs, ax)
        }
        "index_select" => {
            let ax = axis_attr(attrs, xs[0].rank(), false);
            xs[0].index_select(&xs[1], ax)
        }
        "gather" => {
            let ax = axis_attr(attrs, xs[0].rank(), true);
            xs[0].gather(&xs[1], ax)
        }
        "contiguous" => xs[0].contiguous(),
        other => return Err(format!("unsupported candle bridge op: {other}")),
    }
    .map_err(|e| e.to_string())?;
    encode_tensor(&out, &dev_name)
}

fn main() {
    let metal = Device::new_metal(0).ok();
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();

    for line in stdin.lock().lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => break,
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let resp = match serde_json::from_str::<Request>(trimmed) {
            Ok(req) => match eval_request(req, metal.as_ref()) {
                Ok(t) => json!({ "output": t }),
                Err(err) => json!({ "error": err }),
            },
            Err(err) => json!({ "error": format!("invalid request JSON: {err}") }),
        };
        if writeln!(out, "{resp}").is_err() || out.flush().is_err() {
            break;
        }
    }
}
