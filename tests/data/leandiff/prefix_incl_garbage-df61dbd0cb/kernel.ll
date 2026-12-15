
source_filename = "sem_simd_extra.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::simdgroup_matrix" = type { <64 x float> }

@_ZZ19prefix_excl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjS4_jE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4










































define void @prefix_incl_garbage(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = load i32, i32 addrspace(2)* %2, align 4, !tbaa !49, !alias.scope !68, !noalias !71
  %6 = icmp eq i32 %5, %3
  %7 = zext i32 %3 to i64
  br i1 %6, label %12, label %8

8:                                                ; preds = %4
  %9 = getelementptr inbounds [32 x float], [32 x float] addrspace(3)* @_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg, i64 0, i64 %7
  %10 = getelementptr inbounds float, float addrspace(1)* %0, i64 %7
  %11 = load float, float addrspace(1)* %10, align 4, !tbaa !60, !alias.scope !74, !noalias !75
  store float %11, float addrspace(3)* %9, align 4, !tbaa !60
  br label %12

12:                                               ; preds = %4, %8
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #11
  %13 = getelementptr inbounds [32 x float], [32 x float] addrspace(3)* @_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg, i64 0, i64 %7
  %14 = load float, float addrspace(3)* %13, align 4, !tbaa !60
  %15 = tail call float @air.simd_prefix_inclusive_sum.f32(float %14) #11
  %16 = getelementptr inbounds float, float addrspace(1)* %1, i64 %7
  store float %15, float addrspace(1)* %16, align 4, !tbaa !60, !alias.scope !76, !noalias !77
  ret void
}






















































































declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #6








declare float @air.simd_prefix_inclusive_sum.f32(float) local_unnamed_addr #6
















attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }





attributes #6 = { convergent mustprogress nounwind willreturn }




attributes #11 = { convergent nounwind willreturn }





!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!17}
!air.compile_options = !{!42, !43, !44}
!llvm.ident = !{!45}
!air.version = !{!46}
!air.language_version = !{!47}
!air.source_file_name = !{!48}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 1, !"wchar_size", i32 4}
!2 = !{i32 7, !"frame-pointer", i32 2}
!3 = !{i32 7, !"air.max_device_buffers", i32 31}
!4 = !{i32 7, !"air.max_constant_buffers", i32 31}
!5 = !{i32 7, !"air.max_threadgroup_buffers", i32 31}
!6 = !{i32 7, !"air.max_textures", i32 128}
!7 = !{i32 7, !"air.max_read_write_textures", i32 8}
!8 = !{i32 7, !"air.max_samplers", i32 16}

!10 = !{}

!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"in"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!14 = !{i32 2, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"bad"}


!17 = !{void (float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32)* @prefix_incl_garbage, !10, !18}
!18 = !{!12, !13, !14, !19}
!19 = !{i32 3, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lid"}






















!42 = !{!"air.compile.denorms_disable"}
!43 = !{!"air.compile.fast_math_disable"}
!44 = !{!"air.compile.framebuffer_fetch_enable"}
!45 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!46 = !{i32 2, i32 9, i32 0}
!47 = !{!"Metal", i32 4, i32 1, i32 0}
!48 = !{!"sem_simd_extra.metal"}
!49 = !{!50, !50, i64 0}
!50 = !{!"int", !51, i64 0}
!51 = !{!"omnipotent char", !52, i64 0}
!52 = !{!"Simple C++ TBAA"}







!60 = !{!61, !61, i64 0}
!61 = !{!"float", !51, i64 0}






!68 = !{!69}
!69 = distinct !{!69, !70, !"air-alias-scope-arg(2)"}
!70 = distinct !{!70, !"air-alias-scopes(prefix_incl_garbage)"}
!71 = !{!72, !73}
!72 = distinct !{!72, !70, !"air-alias-scope-arg(0)"}
!73 = distinct !{!73, !70, !"air-alias-scope-arg(1)"}
!74 = !{!72}
!75 = !{!73, !69}
!76 = !{!73}
!77 = !{!72, !69}



































