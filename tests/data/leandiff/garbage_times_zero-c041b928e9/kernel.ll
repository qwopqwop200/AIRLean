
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





















































declare void @llvm.lifetime.start.p0i8(i64 immarg, i8* nocapture) #2


declare void @llvm.lifetime.end.p0i8(i64 immarg, i8* nocapture) #2

















































declare i8 @air.normalize_function_constant_predicate.i8(i8) local_unnamed_addr #1






































define void @garbage_times_zero(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3, float addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %4, i32 noundef %5) local_unnamed_addr #6 {
  %7 = alloca i64, align 8
  %8 = alloca [8 x float], align 4
  %9 = bitcast i64* %7 to i8*
  call void @llvm.lifetime.start.p0i8(i64 8, i8* nonnull %9) #13
  %10 = bitcast [8 x float]* %8 to i8*
  call void @llvm.lifetime.start.p0i8(i64 32, i8* nonnull %10) #13
  call void @llvm.memset.p0i8.i64(i8* noundef nonnull align 4 dereferenceable(32) %10, i8 0, i64 32, i1 false)
  %11 = load float, float addrspace(2)* %4, align 4, !tbaa !53, !alias.scope !94, !noalias !97
  %12 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !78, !alias.scope !102, !noalias !103
  %13 = icmp sgt i32 %12, %5
  br i1 %13, label %14, label %23

14:                                               ; preds = %6
  %15 = zext i32 %5 to i64
  %16 = getelementptr inbounds float, float addrspace(1)* %1, i64 %15
  %17 = shl i32 %5, 1
  %18 = zext i32 %17 to i64
  %19 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %18
  %20 = bitcast i32 addrspace(1)* %19 to i64 addrspace(1)*
  %21 = load i64, i64 addrspace(1)* %20, align 4, !tbaa !104, !alias.scope !105, !noalias !106
  store i64 %21, i64* %7, align 8, !tbaa !104
  %22 = load float, float addrspace(1)* %16, align 4, !tbaa !53, !alias.scope !107, !noalias !108
  br label %23

23:                                               ; preds = %14, %6
  %24 = phi float [ 5.000000e-01, %14 ], [ %11, %6 ]
  %25 = phi float [ 1.000000e+00, %14 ], [ 0.000000e+00, %6 ]
  %26 = phi float [ %22, %14 ], [ 0.000000e+00, %6 ]
  %27 = fcmp oeq float %11, 0.000000e+00
  %28 = select i1 %27, float %26, float 1.000000e+00
  br label %31

29:                                               ; preds = %31
  %30 = shl i32 %5, 3
  br label %46

31:                                               ; preds = %23, %31
  %32 = phi i32 [ 0, %23 ], [ %43, %31 ]
  %33 = zext i32 %32 to i64
  %34 = getelementptr inbounds i8, i8* %9, i64 %33
  %35 = load i8, i8* %34, align 1, !tbaa !104
  %36 = and i8 %35, 15
  %37 = zext i8 %36 to i32
  %38 = tail call float @air.convert.f.f32.s.i32(i32 %37) #11
  %39 = tail call float @llvm.fmuladd.f32(float %24, float %38, float %25)
  %40 = getelementptr inbounds [8 x float], [8 x float]* %8, i64 0, i64 %33
  %41 = load float, float* %40, align 4, !tbaa !53
  %42 = tail call float @llvm.fmuladd.f32(float %28, float %39, float %41)
  store float %42, float* %40, align 4, !tbaa !53
  %43 = add nuw nsw i32 %32, 1
  %44 = icmp eq i32 %43, 8
  br i1 %44, label %29, label %31, !llvm.loop !109

45:                                               ; preds = %46
  call void @llvm.lifetime.end.p0i8(i64 32, i8* nonnull %10) #13
  call void @llvm.lifetime.end.p0i8(i64 8, i8* nonnull %9) #13
  ret void

46:                                               ; preds = %29, %46
  %47 = phi i32 [ 0, %29 ], [ %54, %46 ]
  %48 = zext i32 %47 to i64
  %49 = getelementptr inbounds [8 x float], [8 x float]* %8, i64 0, i64 %48
  %50 = load float, float* %49, align 4, !tbaa !53
  %51 = add nuw nsw i32 %47, %30
  %52 = zext i32 %51 to i64
  %53 = getelementptr inbounds float, float addrspace(1)* %2, i64 %52
  store float %50, float addrspace(1)* %53, align 4, !tbaa !53, !alias.scope !111, !noalias !112
  %54 = add nuw nsw i32 %47, 1
  %55 = icmp eq i32 %54, 8
  br i1 %55, label %45, label %46, !llvm.loop !113
}


declare void @llvm.memset.p0i8.i64(i8* nocapture writeonly, i8, i64, i1 immarg) #7


declare float @air.convert.f.f32.s.i32(i32) local_unnamed_addr #1


declare float @llvm.fmuladd.f32(float, float, float) #8








define internal void @_GLOBAL__sub_I_sem_control.metal() #10 section "air.static_init" {
  %1 = load i8, i8 addrspace(2)* @_Z9use_extra.MTL_FC_INIT_0_b, align 1, !tbaa !63, !range !65
  store i8 %1, i8 addrspace(2)* @_ZL9use_extra, align 1, !tbaa !63
  %2 = tail call i8 @air.normalize_function_constant_predicate.i8(i8 %1) #11
  store i8 %2, i8 addrspace(2)* @__metal_implicit_fc_pred_0, align 1
  ret void
}


attributes #1 = { mustprogress nofree nosync nounwind readnone willreturn }
attributes #2 = { argmemonly mustprogress nocallback nofree nosync nounwind willreturn }



attributes #6 = { argmemonly mustprogress nofree nosync nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #7 = { argmemonly mustprogress nofree nounwind willreturn writeonly }
attributes #8 = { mustprogress nocallback nofree nosync nounwind readnone speculatable willreturn }

attributes #10 = { mustprogress nofree nosync nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #11 = { nounwind readnone willreturn }

attributes #13 = { nounwind }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!37}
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


























!37 = !{void (i32 addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, float addrspace(2)*, i32)* @garbage_times_zero, !10, !38}
!38 = !{!39, !40, !41, !42, !43, !44}
!39 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"w"}
!40 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"x"}
!41 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!42 = !{i32 3, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"n"}
!43 = !{i32 4, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 4, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"s_out"}
!44 = !{i32 5, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane"}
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












!78 = !{!79, !79, i64 0}
!79 = !{!"int", !55, i64 0}














!94 = !{!95}
!95 = distinct !{!95, !96, !"air-alias-scope-arg(4)"}
!96 = distinct !{!96, !"air-alias-scopes(garbage_times_zero)"}
!97 = !{!98, !99, !100, !101}
!98 = distinct !{!98, !96, !"air-alias-scope-arg(0)"}
!99 = distinct !{!99, !96, !"air-alias-scope-arg(1)"}
!100 = distinct !{!100, !96, !"air-alias-scope-arg(2)"}
!101 = distinct !{!101, !96, !"air-alias-scope-arg(3)"}
!102 = !{!101}
!103 = !{!98, !99, !100, !95}
!104 = !{!55, !55, i64 0}
!105 = !{!98}
!106 = !{!99, !100, !101, !95}
!107 = !{!99}
!108 = !{!98, !100, !101, !95}
!109 = distinct !{!109, !110}
!110 = !{!"llvm.loop.mustprogress"}
!111 = !{!100}
!112 = !{!98, !99, !101, !95}
!113 = distinct !{!113, !110}
