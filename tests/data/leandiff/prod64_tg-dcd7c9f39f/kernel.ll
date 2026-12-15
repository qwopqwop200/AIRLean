
source_filename = "sem_extent.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { float }

@_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data = internal unnamed_addr addrspace(3) global [32 x i64] undef, align 8




















































































define void @prod64_tg(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i64 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #2 {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %5
  %7 = load i32, i32 addrspace(1)* %6, align 4, !tbaa !50, !alias.scope !98, !noalias !101
  %8 = sext i32 %7 to i64
  %9 = tail call i16 @air.get_simdgroup_size.i16() #7
  br label %10

10:                                               ; preds = %10, %4
  %11 = phi i16 [ 16, %4 ], [ %18, %10 ]
  %12 = phi i64 [ %8, %4 ], [ %17, %10 ]
  %13 = bitcast i64 %12 to <2 x i32>
  %14 = tail call <2 x i32> @air.simd_shuffle_and_fill_down.s.v2i32(<2 x i32> %13, <2 x i32> zeroinitializer, i16 %11, i16 %9) #8
  %15 = freeze <2 x i32> %14
  %16 = bitcast <2 x i32> %15 to i64
  %17 = mul i64 %12, %16
  %18 = lshr i16 %11, 1
  %19 = icmp ult i16 %11, 2
  br i1 %19, label %20, label %10, !llvm.loop !104

20:                                               ; preds = %10
  %21 = bitcast i64 %17 to <2 x i32>
  %22 = tail call <2 x i32> @air.simd_broadcast.s.v2i32(<2 x i32> %21, i16 0) #8
  %23 = and i32 %3, 31
  %24 = icmp eq i32 %23, 0
  br i1 %24, label %25, label %30

25:                                               ; preds = %20
  %26 = lshr i32 %3, 5
  %27 = zext i32 %26 to i64
  %28 = getelementptr inbounds [32 x i64], [32 x i64] addrspace(3)* @_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data, i64 0, i64 %27
  %29 = bitcast i64 addrspace(3)* %28 to <2 x i32> addrspace(3)*
  store <2 x i32> %22, <2 x i32> addrspace(3)* %29, align 8, !tbaa !105
  br label %30

30:                                               ; preds = %25, %20
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #8
  %31 = icmp ult i32 %3, 32
  br i1 %31, label %32, label %57

32:                                               ; preds = %30
  %33 = load i32, i32 addrspace(2)* %2, align 4, !tbaa !50, !alias.scope !107, !noalias !108
  %34 = add i32 %33, 31
  %35 = lshr i32 %34, 5
  %36 = icmp ugt i32 %35, %3
  br i1 %36, label %37, label %40

37:                                               ; preds = %32
  %38 = getelementptr inbounds [32 x i64], [32 x i64] addrspace(3)* @_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data, i64 0, i64 %5
  %39 = load i64, i64 addrspace(3)* %38, align 8, !tbaa !105
  br label %40

40:                                               ; preds = %32, %37
  %41 = phi i64 [ %39, %37 ], [ 1, %32 ]
  br label %42

42:                                               ; preds = %42, %40
  %43 = phi i16 [ 16, %40 ], [ %50, %42 ]
  %44 = phi i64 [ %41, %40 ], [ %49, %42 ]
  %45 = bitcast i64 %44 to <2 x i32>
  %46 = tail call <2 x i32> @air.simd_shuffle_and_fill_down.s.v2i32(<2 x i32> %45, <2 x i32> zeroinitializer, i16 %43, i16 %9) #8
  %47 = freeze <2 x i32> %46
  %48 = bitcast <2 x i32> %47 to i64
  %49 = mul i64 %44, %48
  %50 = lshr i16 %43, 1
  %51 = icmp ult i16 %43, 2
  br i1 %51, label %52, label %42, !llvm.loop !104

52:                                               ; preds = %42
  %53 = bitcast i64 %49 to <2 x i32>
  %54 = tail call <2 x i32> @air.simd_broadcast.s.v2i32(<2 x i32> %53, i16 0) #8
  %55 = icmp eq i32 %3, 0
  br i1 %55, label %56, label %57

56:                                               ; preds = %52
  store <2 x i32> %54, <2 x i32> addrspace(3)* bitcast ([32 x i64] addrspace(3)* @_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data to <2 x i32> addrspace(3)*), align 8, !tbaa !105
  br label %57

57:                                               ; preds = %52, %56, %30
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #8
  %58 = icmp eq i32 %3, 0
  br i1 %58, label %59, label %61

59:                                               ; preds = %57
  %60 = load i64, i64 addrspace(3)* getelementptr inbounds ([32 x i64], [32 x i64] addrspace(3)* @_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data, i64 0, i64 0), align 8, !tbaa !105
  store i64 %60, i64 addrspace(1)* %1, align 8, !tbaa !105, !alias.scope !109, !noalias !110
  br label %61

61:                                               ; preds = %59, %57
  ret void
}














declare i16 @air.get_simdgroup_size.i16() local_unnamed_addr #4


declare <2 x i32> @air.simd_shuffle_and_fill_down.s.v2i32(<2 x i32>, <2 x i32>, i16, i16) local_unnamed_addr #5


declare <2 x i32> @air.simd_broadcast.s.v2i32(<2 x i32>, i16) local_unnamed_addr #5


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #5






attributes #2 = { convergent mustprogress nounwind "frame-pointer"="all" "min-legal-vector-width"="64" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }

attributes #4 = { mustprogress nofree nosync nounwind readnone willreturn }
attributes #5 = { convergent mustprogress nounwind willreturn }

attributes #7 = { nounwind readnone willreturn }
attributes #8 = { convergent nounwind willreturn }


!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!32}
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





















!32 = !{void (i32 addrspace(1)*, i64 addrspace(1)*, i32 addrspace(2)*, i32)* @prod64_tg, !10, !33}
!33 = !{!34, !35, !36, !37}
!34 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!35 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 8, !"air.arg_type_align_size", i32 8, !"air.arg_type_name", !"long", !"air.arg_name", !"out"}
!36 = !{i32 2, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"size"}
!37 = !{i32 3, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"idx"}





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























!77 = !{!"llvm.loop.mustprogress"}




















!98 = !{!99}
!99 = distinct !{!99, !100, !"air-alias-scope-arg(0)"}
!100 = distinct !{!100, !"air-alias-scopes(prod64_tg)"}
!101 = !{!102, !103}
!102 = distinct !{!102, !100, !"air-alias-scope-arg(1)"}
!103 = distinct !{!103, !100, !"air-alias-scope-arg(2)"}
!104 = distinct !{!104, !77}
!105 = !{!106, !106, i64 0}
!106 = !{!"long", !52, i64 0}
!107 = !{!103}
!108 = !{!99, !102}
!109 = !{!102}
!110 = !{!99, !103}





