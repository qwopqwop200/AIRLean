
source_filename = "sem_pointers.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%struct.Ptrs = type { float addrspace(1)*, float addrspace(1)* }

@_ZZ13gep_roundtripPU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKDv2_ijE2tg = internal unnamed_addr addrspace(3) global [64 x float] undef, align 4



































































define void @opt_scale(float addrspace(1)* nocapture noundef "air-buffer-no-alias" %0, float addrspace(1)* noundef readonly "air-buffer-no-alias" %1, i32 noundef %2) local_unnamed_addr #1 {
  %4 = icmp eq float addrspace(1)* %1, null
  %5 = zext i32 %2 to i64
  %6 = getelementptr inbounds float, float addrspace(1)* %0, i64 %5
  %7 = load float, float addrspace(1)* %6, align 4, !tbaa !57
  br i1 %4, label %11, label %8

8:                                                ; preds = %3
  %9 = load float, float addrspace(1)* %1, align 4, !tbaa !57, !alias.scope !80, !noalias !83
  %10 = fdiv float %7, %9
  br label %11

11:                                               ; preds = %3, %8
  %12 = phi float [ %10, %8 ], [ %7, %3 ]
  %13 = getelementptr inbounds float, float addrspace(1)* %0, i64 %5
  store float %12, float addrspace(1)* %13, align 4, !tbaa !57, !alias.scope !83, !noalias !80
  ret void
}







































attributes #1 = { argmemonly mustprogress nofree norecurse nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }




!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!28}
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






!17 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}










!28 = !{void (float addrspace(1)*, float addrspace(1)*, i32)* @opt_scale, !10, !29}
!29 = !{!30, !31, !17}
!30 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!31 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"scale"}






!38 = !{!"air.compile.denorms_disable"}
!39 = !{!"air.compile.fast_math_disable"}
!40 = !{!"air.compile.framebuffer_fetch_enable"}
!41 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!42 = !{i32 2, i32 9, i32 0}
!43 = !{!"Metal", i32 4, i32 1, i32 0}
!44 = !{!"sem_pointers.metal"}



!48 = !{!"omnipotent char", !49, i64 0}
!49 = !{!"Simple C++ TBAA"}







!57 = !{!58, !58, i64 0}
!58 = !{!"float", !48, i64 0}





















!80 = !{!81}
!81 = distinct !{!81, !82, !"air-alias-scope-arg(1)"}
!82 = distinct !{!82, !"air-alias-scopes(opt_scale)"}
!83 = !{!84}
!84 = distinct !{!84, !82, !"air-alias-scope-arg(0)"}















