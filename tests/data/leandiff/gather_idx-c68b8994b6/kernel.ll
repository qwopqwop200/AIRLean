
source_filename = "sem_pointers.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%struct.Ptrs = type { float addrspace(1)*, float addrspace(1)* }

@_ZZ13gep_roundtripPU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKDv2_ijE2tg = internal unnamed_addr addrspace(3) global [64 x float] undef, align 4




































define void @gather_idx(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #1 {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %5
  %7 = load i32, i32 addrspace(1)* %6, align 4, !tbaa !55, !alias.scope !65, !noalias !68
  %8 = zext i32 %7 to i64
  %9 = getelementptr inbounds float, float addrspace(1)* %0, i64 %8
  %10 = load float, float addrspace(1)* %9, align 4, !tbaa !57, !alias.scope !71, !noalias !72
  %11 = getelementptr inbounds float, float addrspace(1)* %2, i64 %5
  store float %10, float addrspace(1)* %11, align 4, !tbaa !57, !alias.scope !73, !noalias !74
  ret void
}













































































attributes #1 = { argmemonly mustprogress nofree norecurse nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }




!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!21}
!air.compile_options = !{!38, !39, !40}
!llvm.ident = !{!41}
!air.version = !{!42}
!air.language_version = !{!43}
!air.source_file_name = !{!44}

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



!14 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"src"}

!16 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"idx"}




!21 = !{void (float addrspace(1)*, i32 addrspace(1)*, float addrspace(1)*, i32)* @gather_idx, !10, !22}
!22 = !{!14, !16, !23, !24}
!23 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!24 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}













!38 = !{!"air.compile.denorms_disable"}
!39 = !{!"air.compile.fast_math_disable"}
!40 = !{!"air.compile.framebuffer_fetch_enable"}
!41 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!42 = !{i32 2, i32 9, i32 0}
!43 = !{!"Metal", i32 4, i32 1, i32 0}
!44 = !{!"sem_pointers.metal"}



!48 = !{!"omnipotent char", !49, i64 0}
!49 = !{!"Simple C++ TBAA"}





!55 = !{!56, !56, i64 0}
!56 = !{!"int", !48, i64 0}
!57 = !{!58, !58, i64 0}
!58 = !{!"float", !48, i64 0}






!65 = !{!66}
!66 = distinct !{!66, !67, !"air-alias-scope-arg(1)"}
!67 = distinct !{!67, !"air-alias-scopes(gather_idx)"}
!68 = !{!69, !70}
!69 = distinct !{!69, !67, !"air-alias-scope-arg(0)"}
!70 = distinct !{!70, !67, !"air-alias-scope-arg(2)"}
!71 = !{!69}
!72 = !{!66, !70}
!73 = !{!70}
!74 = !{!69, !66}

























