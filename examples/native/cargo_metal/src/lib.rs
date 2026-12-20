//! Minimal `cargo test` recipe for recording Rust Metal tests under AIRLean.
//!
//! Build without running (`cargo test --no-run --message-format=json`), then pass each
//! compiled test executable in `target/debug/deps/` to `airlean check -- <BIN>`.

#[cfg(test)]
mod tests {
    use metal::{Device, MTLResourceOptions, MTLSize};

    #[test]
    fn metal_add_one() {
        let dev = Device::system_default().expect("Metal device");
        let src = r#"
            #include <metal_stdlib>
            using namespace metal;
            kernel void rust_add1(device const float *a [[buffer(0)]],
                                  device float *b [[buffer(1)]],
                                  uint gid [[thread_position_in_grid]]) {
                b[gid] = a[gid] + 1.0f;
            }
        "#;
        let lib = dev.new_library_with_source(src, &metal::CompileOptions::new()).unwrap();
        let fn_ = lib.get_function("rust_add1", None).unwrap();
        let pso = dev.new_compute_pipeline_state_with_function(&fn_).unwrap();
        let n = 32usize;
        let a = dev.new_buffer((n * 4) as u64, MTLResourceOptions::StorageModeShared);
        let b = dev.new_buffer((n * 4) as u64, MTLResourceOptions::StorageModeShared);
        unsafe {
            let ap = a.contents() as *mut f32;
            for i in 0..n {
                *ap.add(i) = i as f32;
            }
        }
        let q = dev.new_command_queue();
        let cb = q.new_command_buffer();
        let enc = cb.new_compute_command_encoder();
        enc.set_compute_pipeline_state(&pso);
        enc.set_buffer(0, Some(&a), 0);
        enc.set_buffer(1, Some(&b), 0);
        enc.dispatch_threads(MTLSize::new(n as u64, 1, 1), MTLSize::new(32, 1, 1));
        enc.end_encoding();
        cb.commit();
        cb.wait_until_completed();
        unsafe {
            let bp = b.contents() as *const f32;
            for i in 0..n {
                assert_eq!(*bp.add(i), (i as f32) + 1.0);
            }
        }
    }
}
