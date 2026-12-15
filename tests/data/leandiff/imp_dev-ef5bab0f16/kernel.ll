
source_filename = "taint_memory.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ7imp_memPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE3idx = internal unnamed_addr addrspace(3) global i32 undef, align 4
@_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1 = internal unnamed_addr addrspace(3) global i32 undef, align 4











































define void @imp_dev(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3, i32 addrspace(1)* noundef "air-buffer-no-alias" %4) local_unnamed_addr #1 {
  %6 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !47, !alias.scope !66, !noalias !69
  store volatile i32 %6, i32 addrspace(1)* %4, align 4, !tbaa !47, !alias.scope !74, !noalias !75
  %7 = load float, float addrspace(1)* %0, align 4, !tbaa !58, !alias.scope !76, !noalias !77
  %8 = fcmp ogt float %7, 2.000000e+00
  br i1 %8, label %9, label %10

9:                                                ; preds = %5
  store volatile i32 0, i32 addrspace(1)* %4, align 4, !tbaa !47, !alias.scope !74, !noalias !75
  br label %10

10:                                               ; preds = %9, %5
  %11 = load volatile i32, i32 addrspace(1)* %4, align 4, !tbaa !47, !alias.scope !74, !noalias !75
  %12 = zext i32 %11 to i64
  %13 = getelementptr inbounds float, float addrspace(1)* %1, i64 %12
  %14 = load float, float addrspace(1)* %13, align 4, !tbaa !58, !alias.scope !78, !noalias !79
  store float %14, float addrspace(1)* %2, align 4, !tbaa !58, !alias.scope !80, !noalias !81
  ret void
}





















































































































































































































attributes #1 = { argmemonly mustprogress nofree norecurse nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }










!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!17}
!air.compile_options = !{!40, !41, !42}
!llvm.ident = !{!43}
!air.version = !{!44}
!air.language_version = !{!45}
!air.source_file_name = !{!46}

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

!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"gen"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"data"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!15 = !{i32 3, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}

!17 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32 addrspace(1)*)* @imp_dev, !10, !18}
!18 = !{!12, !13, !14, !15, !19}
!19 = !{i32 4, !"air.buffer", !"air.location_index", i32 4, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"s"}




















!40 = !{!"air.compile.denorms_disable"}
!41 = !{!"air.compile.fast_math_disable"}
!42 = !{!"air.compile.framebuffer_fetch_enable"}
!43 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!44 = !{i32 2, i32 9, i32 0}
!45 = !{!"Metal", i32 4, i32 1, i32 0}
!46 = !{!"taint_memory.metal"}
!47 = !{!48, !48, i64 0}
!48 = !{!"int", !49, i64 0}
!49 = !{!"omnipotent char", !50, i64 0}
!50 = !{!"Simple C++ TBAA"}







!58 = !{!59, !59, i64 0}
!59 = !{!"float", !49, i64 0}






!66 = !{!67}
!67 = distinct !{!67, !68, !"air-alias-scope-arg(3)"}
!68 = distinct !{!68, !"air-alias-scopes(imp_dev)"}
!69 = !{!70, !71, !72, !73}
!70 = distinct !{!70, !68, !"air-alias-scope-arg(0)"}
!71 = distinct !{!71, !68, !"air-alias-scope-arg(1)"}
!72 = distinct !{!72, !68, !"air-alias-scope-arg(2)"}
!73 = distinct !{!73, !68, !"air-alias-scope-arg(4)"}
!74 = !{!73}
!75 = !{!70, !71, !72, !67}
!76 = !{!70}
!77 = !{!71, !72, !67, !73}
!78 = !{!71}
!79 = !{!70, !72, !67, !73}
!80 = !{!72}
!81 = !{!70, !71, !67, !73}



























































































































