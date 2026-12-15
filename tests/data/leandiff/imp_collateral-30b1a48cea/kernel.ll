
source_filename = "taint_memory.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ7imp_memPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE3idx = internal unnamed_addr addrspace(3) global i32 undef, align 4
@_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1 = internal unnamed_addr addrspace(3) global i32 undef, align 4




























































































define void @imp_collateral(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3, i32 noundef %4) local_unnamed_addr #0 {
  %6 = icmp eq i32 %4, 0
  br i1 %6, label %7, label %9

7:                                                ; preds = %5
  %8 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !47, !alias.scope !100, !noalias !103
  store i32 %8, i32 addrspace(3)* @_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1, align 4, !tbaa !47
  br label %9

9:                                                ; preds = %7, %5
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #8
  %10 = icmp eq i32 %4, 1
  br i1 %10, label %11, label %16

11:                                               ; preds = %9
  %12 = load i32, i32 addrspace(3)* @_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1, align 4, !tbaa !47
  %13 = zext i32 %12 to i64
  %14 = getelementptr inbounds float, float addrspace(1)* %1, i64 %13
  %15 = load float, float addrspace(1)* %14, align 4, !tbaa !58, !alias.scope !107, !noalias !108
  store float %15, float addrspace(1)* %2, align 4, !tbaa !58, !alias.scope !109, !noalias !110
  br label %16

16:                                               ; preds = %11, %9
  ret void
}



























































































































































declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #7

attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }






attributes #7 = { convergent mustprogress nounwind willreturn }
attributes #8 = { convergent nounwind willreturn }



!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!23}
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


!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"data"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!15 = !{i32 3, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}
!16 = !{i32 4, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"l"}






!23 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32)* @imp_collateral, !10, !24}
!24 = !{!25, !13, !14, !15, !16}
!25 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"gen", !"air.arg_unused"}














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








































!100 = !{!101}
!101 = distinct !{!101, !102, !"air-alias-scope-arg(3)"}
!102 = distinct !{!102, !"air-alias-scopes(imp_collateral)"}
!103 = !{!104, !105, !106}
!104 = distinct !{!104, !102, !"air-alias-scope-arg(0)"}
!105 = distinct !{!105, !102, !"air-alias-scope-arg(1)"}
!106 = distinct !{!106, !102, !"air-alias-scope-arg(2)"}
!107 = !{!105}
!108 = !{!104, !106, !101}
!109 = !{!106}
!110 = !{!104, !105, !101}






























































































