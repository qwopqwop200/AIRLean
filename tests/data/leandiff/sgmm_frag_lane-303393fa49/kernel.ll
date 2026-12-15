
source_filename = "sem_simd_extra.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::simdgroup_matrix" = type { <64 x float> }

@_ZZ19prefix_excl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjS4_jE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4




































declare void @llvm.lifetime.start.p0i8(i64 immarg, i8* nocapture) #1


declare void @llvm.lifetime.end.p0i8(i64 immarg, i8* nocapture) #1

















































































define void @sgmm_frag_lane(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #5 {
  %5 = alloca [2 x %"struct.metal::simdgroup_matrix"], align 256
  %6 = bitcast [2 x %"struct.metal::simdgroup_matrix"]* %5 to i8*
  call void @llvm.lifetime.start.p0i8(i64 512, i8* nonnull %6) #12
  %7 = tail call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32(float addrspace(1)* nocapture readonly %0, <2 x i64> <i64 8, i64 8>, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer) #15
  %8 = getelementptr inbounds [2 x %"struct.metal::simdgroup_matrix"], [2 x %"struct.metal::simdgroup_matrix"]* %5, i64 0, i64 0, i32 0
  store <64 x float> %7, <64 x float>* %8, align 256, !tbaa !60
  %9 = getelementptr inbounds float, float addrspace(1)* %0, i64 64
  %10 = tail call <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32(float addrspace(1)* nocapture readonly %9, <2 x i64> <i64 8, i64 8>, <2 x i64> <i64 1, i64 8>, <2 x i64> zeroinitializer) #15
  %11 = getelementptr inbounds [2 x %"struct.metal::simdgroup_matrix"], [2 x %"struct.metal::simdgroup_matrix"]* %5, i64 0, i64 1, i32 0
  store <64 x float> %10, <64 x float>* %11, align 256, !tbaa !60
  %12 = load i32, i32 addrspace(2)* %2, align 4, !tbaa !49, !alias.scope !105, !noalias !108
  %13 = and i32 %12, 1
  %14 = zext i32 %13 to i64
  %15 = tail call <64 x float> @air.simdgroup_matrix_8x8_multiply_accumulate.v64f32.v64f32.v64f32.v64f32(<64 x float> %7, <64 x float> %10, <64 x float> zeroinitializer) #11
  %16 = getelementptr inbounds [2 x %"struct.metal::simdgroup_matrix"], [2 x %"struct.metal::simdgroup_matrix"]* %5, i64 0, i64 %14, i32 0
  store <64 x float> %15, <64 x float>* %16, align 256, !tbaa !60
  %17 = lshr i32 %12, 1
  %18 = zext i32 %17 to i64
  %19 = getelementptr inbounds [2 x %"struct.metal::simdgroup_matrix"], [2 x %"struct.metal::simdgroup_matrix"]* %5, i64 0, i64 %14, i32 0, i64 %18
  %20 = load float, float* %19, align 4, !tbaa !60
  %21 = zext i32 %3 to i64
  %22 = getelementptr inbounds float, float addrspace(1)* %1, i64 %21
  store float %20, float addrspace(1)* %22, align 4, !tbaa !60, !alias.scope !111, !noalias !112
  call void @llvm.lifetime.end.p0i8(i64 512, i8* nonnull %6) #12
  ret void
}




















declare <64 x float> @air.simdgroup_matrix_8x8_load.v64f32.p1f32(float addrspace(1)* nocapture readonly, <2 x i64>, <2 x i64>, <2 x i64>) local_unnamed_addr #9


declare <64 x float> @air.simdgroup_matrix_8x8_multiply_accumulate.v64f32.v64f32.v64f32.v64f32(<64 x float>, <64 x float>, <64 x float>) local_unnamed_addr #6





attributes #1 = { argmemonly mustprogress nocallback nofree nosync nounwind willreturn }



attributes #5 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="2048" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #6 = { convergent mustprogress nounwind willreturn }


attributes #9 = { convergent mustprogress nofree nounwind readonly willreturn }

attributes #11 = { convergent nounwind willreturn }
attributes #12 = { nounwind }


attributes #15 = { convergent nounwind readonly willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!36}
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

























!36 = !{void (float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32)* @sgmm_frag_lane, !10, !37}
!37 = !{!38, !39, !40, !41}
!38 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"A"}
!39 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"C"}
!40 = !{i32 2, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"k"}
!41 = !{i32 3, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane"}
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











































!105 = !{!106}
!106 = distinct !{!106, !107, !"air-alias-scope-arg(2)"}
!107 = distinct !{!107, !"air-alias-scopes(sgmm_frag_lane)"}
!108 = !{!109, !110}
!109 = distinct !{!109, !107, !"air-alias-scope-arg(0)"}
!110 = distinct !{!110, !107, !"air-alias-scope-arg(1)"}
!111 = !{!110}
!112 = !{!109, !106}
