
source_filename = "sem_control.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ24garbage_branch_discardedPU9MTLdevicefjjjjE4sums = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZZ29garbage_branch_controls_storePU9MTLdevicefjjjE4sums = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZL9use_extra = internal unnamed_addr addrspace(2) global i8 undef, align 1
@_Z9use_extra.MTL_FC_INIT_0_b = linkonce_odr hidden local_unnamed_addr addrspace(2) externally_initialized constant i8 undef, section "air.fc_initializer", align 1
@__metal_implicit_fc_pred_0 = internal addrspace(2) global i8 0, align 1
@llvm.global_ctors = appending global [1 x { i32, void ()*, i8* }] [{ i32, void ()*, i8* } { i32 65535, void ()* @_GLOBAL__sub_I_sem_control.metal, i8* null }]
@llvm.compiler.used = appending global [1 x i8*] [i8* addrspacecast (i8 addrspace(2)* @__metal_implicit_fc_pred_0 to i8*)], section "llvm.metadata"










































































































declare i8 @air.normalize_function_constant_predicate.i8(i8) local_unnamed_addr #1


define void @alias_pointer_compare(float addrspace(1)* noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3, i32 noundef %4) local_unnamed_addr #4 {
  %6 = zext i32 %4 to i64
  %7 = getelementptr inbounds float, float addrspace(1)* %0, i64 %6
  %8 = load float, float addrspace(1)* %7, align 4, !tbaa !53, !alias.scope !71, !noalias !74
  %9 = icmp eq float addrspace(1)* %1, %0
  br i1 %9, label %17, label %10

10:                                               ; preds = %5
  %11 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !78, !alias.scope !80, !noalias !81
  %12 = add i32 %11, %4
  %13 = zext i32 %12 to i64
  %14 = getelementptr inbounds float, float addrspace(1)* %1, i64 %13
  %15 = load float, float addrspace(1)* %14, align 4, !tbaa !53, !alias.scope !82, !noalias !83
  %16 = fadd float %8, %15
  br label %17

17:                                               ; preds = %10, %5
  %18 = phi float [ %16, %10 ], [ %8, %5 ]
  %19 = getelementptr inbounds float, float addrspace(1)* %2, i64 %6
  store float %18, float addrspace(1)* %19, align 4, !tbaa !53, !alias.scope !84, !noalias !85
  ret void
}







































































































define internal void @_GLOBAL__sub_I_sem_control.metal() #10 section "air.static_init" {
  %1 = load i8, i8 addrspace(2)* @_Z9use_extra.MTL_FC_INIT_0_b, align 1, !tbaa !63, !range !65
  store i8 %1, i8 addrspace(2)* @_ZL9use_extra, align 1, !tbaa !63
  %2 = tail call i8 @air.normalize_function_constant_predicate.i8(i8 %1) #11
  store i8 %2, i8 addrspace(2)* @__metal_implicit_fc_pred_0, align 1
  ret void
}


attributes #1 = { mustprogress nofree nosync nounwind readnone willreturn }


attributes #4 = { argmemonly mustprogress nofree norecurse nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }





attributes #10 = { mustprogress nofree nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #11 = { nounwind readnone willreturn }



!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!24}
!air.compile_options = !{!45, !46, !47}
!air.function_constants = !{!48}
!llvm.ident = !{!49}
!air.version = !{!50}
!air.language_version = !{!51}
!air.source_file_name = !{!52}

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













!24 = !{void (float addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32)* @alias_pointer_compare, !10, !25}
!25 = !{!26, !27, !28, !29, !30}
!26 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"src0"}
!27 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"src2"}
!28 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"dst"}
!29 = !{i32 3, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}
!30 = !{i32 4, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"i"}














!45 = !{!"air.compile.denorms_disable"}
!46 = !{!"air.compile.fast_math_disable"}
!47 = !{!"air.compile.framebuffer_fetch_enable"}
!48 = !{i8 addrspace(2)* @_Z9use_extra.MTL_FC_INIT_0_b, !"bool", !"use_extra", i32 0}
!49 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!50 = !{i32 2, i32 9, i32 0}
!51 = !{!"Metal", i32 4, i32 1, i32 0}
!52 = !{!"sem_control.metal"}
!53 = !{!54, !54, i64 0}
!54 = !{!"float", !55, i64 0}
!55 = !{!"omnipotent char", !56, i64 0}
!56 = !{!"Simple C++ TBAA"}






!63 = !{!64, !64, i64 0}
!64 = !{!"bool", !55, i64 0}
!65 = !{i8 0, i8 2}





!71 = !{!72}
!72 = distinct !{!72, !73, !"air-alias-scope-arg(0)"}
!73 = distinct !{!73, !"air-alias-scopes(alias_pointer_compare)"}
!74 = !{!75, !76, !77}
!75 = distinct !{!75, !73, !"air-alias-scope-arg(1)"}
!76 = distinct !{!76, !73, !"air-alias-scope-arg(2)"}
!77 = distinct !{!77, !73, !"air-alias-scope-arg(3)"}
!78 = !{!79, !79, i64 0}
!79 = !{!"int", !55, i64 0}
!80 = !{!77}
!81 = !{!72, !75, !76}
!82 = !{!75}
!83 = !{!72, !76, !77}
!84 = !{!76}
!85 = !{!72, !75, !77}




























