    [[max_total_threads_per_threadgroup(1024)]]
    kernel void generated_kernel_0(
        device long* out_ptr0,
        constant float* in_ptr0,
        constant long& ks0,
        constant long& xnumel,
        constant long& r0_numel,
        uint2 thread_pos [[thread_position_in_grid]],
        uint2 group_pos [[thread_position_in_threadgroup]]
    ) {
        auto xindex = thread_pos.x;
        auto r0_index = thread_pos.y;
        int x0 = xindex;
        threadgroup float tmp_acc_0[32];
        threadgroup long tmp_acc_1[32];
        float tmp_acc_2 = ::c10::metal::MaxOp<float>::identity();
        long tmp_acc_3 = 0;
        for(auto r0__cnt = 0; r0__cnt < static_cast<int>(metal::floor(static_cast<float>(0.999023437500000 + 0.000976562500000000*r0_numel))); ++r0__cnt) {
            int r0__linear_idx = 1024 * r0__cnt + r0_index;
            if (r0__linear_idx >= r0_numel) break;
            int r0_1 = r0__linear_idx;
            auto tmp0 = in_ptr0[r0_1 + ks0*x0];

            if (::c10::metal::MaxOp<float>::replace(static_cast<float>(tmp0), tmp_acc_2)) {
                tmp_acc_2 = static_cast<float>(tmp0);
                tmp_acc_3 = r0__linear_idx;
            }
        }
        auto tmp1 = c10::metal::threadgroup_argmax(tmp_acc_0, tmp_acc_1, static_cast<float>(tmp_acc_2), tmp_acc_3, r0_index * 1, metal::min(static_cast<decltype(1024+r0_numel)>(1024), static_cast<decltype(1024+r0_numel)>(r0_numel)));
        if (r0_index == 0) out_ptr0[x0] = static_cast<long>(tmp1);
    }

