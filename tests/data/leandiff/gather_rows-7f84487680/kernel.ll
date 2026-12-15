
source_filename = "sem_extent.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { float }

@_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data = internal unnamed_addr addrspace(3) global [32 x i64] undef, align 8


define void @gather_rows(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %5
  %7 = load i32, i32 addrspace(1)* %6, align 4, !tbaa !50, !alias.scope !54, !noalias !57
  %8 = sext i32 %7 to i64
  %9 = getelementptr inbounds float, float addrspace(1)* %0, i64 %8
  %10 = load float, float addrspace(1)* %9, align 4, !tbaa !60, !alias.scope !62, !noalias !63
  %11 = getelementptr inbounds float, float addrspace(1)* %2, i64 %5
  store float %10, float addrspace(1)* %11, align 4, !tbaa !60, !alias.scope !64, !noalias !65
  ret void
}






























































































































































































attributes #0 = { argmemonly mustprogress nofree norecurse nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }










!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!9}
!air.compile_options = !{!43, !44, !45}
!llvm.ident = !{!46}
!air.version = !{!47}
!air.language_version = !{!48}
!air.source_file_name = !{!49}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 1, !"wchar_size", i32 4}
!2 = !{i32 7, !"frame-pointer", i32 2}
!3 = !{i32 7, !"air.max_device_buffers", i32 31}
!4 = !{i32 7, !"air.max_constant_buffers", i32 31}
!5 = !{i32 7, !"air.max_threadgroup_buffers", i32 31}
!6 = !{i32 7, !"air.max_textures", i32 128}
!7 = !{i32 7, !"air.max_read_write_textures", i32 8}
!8 = !{i32 7, !"air.max_samplers", i32 16}
!9 = !{void (float addrspace(1)*, i32 addrspace(1)*, float addrspace(1)*, i32)* @gather_rows, !10, !11}
!10 = !{}
!11 = !{!12, !13, !14, !15}
!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"w"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"idx"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!15 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"t"}



























!43 = !{!"air.compile.denorms_disable"}
!44 = !{!"air.compile.fast_math_disable"}
!45 = !{!"air.compile.framebuffer_fetch_enable"}
!46 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!47 = !{i32 2, i32 9, i32 0}
!48 = !{!"Metal", i32 4, i32 1, i32 0}
!49 = !{!"sem_extent.metal"}
!50 = !{!51, !51, i64 0}
!51 = !{!"int", !52, i64 0}
!52 = !{!"omnipotent char", !53, i64 0}
!53 = !{!"Simple C++ TBAA"}
!54 = !{!55}
!55 = distinct !{!55, !56, !"air-alias-scope-arg(1)"}
!56 = distinct !{!56, !"air-alias-scopes(gather_rows)"}
!57 = !{!58, !59}
!58 = distinct !{!58, !56, !"air-alias-scope-arg(0)"}
!59 = distinct !{!59, !56, !"air-alias-scope-arg(2)"}
!60 = !{!61, !61, i64 0}
!61 = !{!"float", !52, i64 0}
!62 = !{!58}
!63 = !{!55, !59}
!64 = !{!59}
!65 = !{!58, !55}


















































