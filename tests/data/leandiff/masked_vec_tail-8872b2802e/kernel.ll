
source_filename = "sem_extent.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { float }

@_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data = internal unnamed_addr addrspace(3) global [32 x i64] undef, align 8















define void @masked_vec_tail(<4 x float> addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #1 {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds <4 x float>, <4 x float> addrspace(1)* %0, i64 %5
  %7 = load <4 x float>, <4 x float> addrspace(1)* %6, align 16, !tbaa !60, !alias.scope !66, !noalias !69
  %8 = shl i32 %3, 2
  %9 = load i32, i32 addrspace(2)* %2, align 4, !tbaa !50, !alias.scope !72, !noalias !73
  br label %11

10:                                               ; preds = %19
  ret void

11:                                               ; preds = %4, %19
  %12 = phi i32 [ 0, %4 ], [ %20, %19 ]
  %13 = add nuw nsw i32 %12, %8
  %14 = icmp ult i32 %13, %9
  br i1 %14, label %15, label %19

15:                                               ; preds = %11
  %16 = zext i32 %13 to i64
  %17 = getelementptr inbounds float, float addrspace(1)* %1, i64 %16
  %18 = extractelement <4 x float> %7, i32 %12
  store float %18, float addrspace(1)* %17, align 4, !tbaa !60, !alias.scope !74, !noalias !75
  br label %19

19:                                               ; preds = %15, %11
  %20 = add nuw nsw i32 %12, 1
  %21 = icmp eq i32 %20, 4
  br i1 %21, label %10, label %11, !llvm.loop !76
}
































































































































































attributes #1 = { argmemonly mustprogress nofree norecurse nosync nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }









!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!16}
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

!10 = !{}




!15 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"t"}
!16 = !{void (<4 x float> addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32)* @masked_vec_tail, !10, !17}
!17 = !{!18, !19, !20, !15}
!18 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 16, !"air.arg_type_align_size", i32 16, !"air.arg_type_name", !"float4", !"air.arg_name", !"w"}
!19 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!20 = !{i32 2, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}






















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






!60 = !{!61, !61, i64 0}
!61 = !{!"float", !52, i64 0}




!66 = !{!67}
!67 = distinct !{!67, !68, !"air-alias-scope-arg(0)"}
!68 = distinct !{!68, !"air-alias-scopes(masked_vec_tail)"}
!69 = !{!70, !71}
!70 = distinct !{!70, !68, !"air-alias-scope-arg(1)"}
!71 = distinct !{!71, !68, !"air-alias-scope-arg(2)"}
!72 = !{!71}
!73 = !{!67, !70}
!74 = !{!70}
!75 = !{!67, !71}
!76 = distinct !{!76, !77}
!77 = !{!"llvm.loop.mustprogress"}






































