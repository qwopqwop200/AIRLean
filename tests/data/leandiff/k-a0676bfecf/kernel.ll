
source_filename = "src_3147b3cbbe058a46fd6bde53.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"


define void @k(i32 addrspace(1)* nocapture noundef readnone "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readnone "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = mul i32 %8, -1640531535
  %15 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %13
  %16 = load i32, i32 addrspace(1)* %15, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %17 = getelementptr inbounds half, half addrspace(1)* %3, i64 %13
  %18 = load half, half addrspace(1)* %17, align 2, !tbaa !44, !alias.scope !46, !noalias !47
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  %19 = add i32 %9, -65535
  %20 = or i32 %9, 1
  %21 = urem i32 %19, %20
  %22 = tail call float @air.convert.f.f32.u.i32(i32 %14) #4
  %23 = tail call float @air.floor.f32(float %22) #4
  %24 = tail call i32 @air.max.s.i32(i32 %16, i32 %16) #4
  %25 = tail call float @air.convert.f.f32.s.i32(i32 %24) #4
  %26 = tail call float @air.fabs.f32(float %23) #4
  %27 = fcmp oeq float %25, %26
  br i1 %27, label %28, label %33

28:                                               ; preds = %12
  %29 = fcmp uno float %23, 0.000000e+00
  %30 = select i1 %29, i32 %9, i32 %21
  %31 = and i32 %30, 31
  %32 = lshr i32 3, %31
  br label %46

33:                                               ; preds = %12
  %34 = or i32 %14, 1
  %35 = udiv i32 1585214350, %34
  %36 = bitcast float %23 to i32
  %37 = and i32 %36, 2147483647
  %38 = icmp ugt i32 %37, 2139095040
  br i1 %38, label %43, label %39

39:                                               ; preds = %33
  %40 = tail call float @air.clamp.f32(float %23, float 0.000000e+00, float 0x41EFFFFFE0000000) #4
  %41 = tail call i32 @air.convert.u.i32.f.f32(float %40) #4
  %42 = and i32 %41, 31
  br label %43

43:                                               ; preds = %33, %39
  %44 = phi i32 [ %42, %39 ], [ 0, %33 ]
  %45 = shl i32 %35, %44
  br label %46

46:                                               ; preds = %43, %28
  %47 = phi i32 [ %32, %28 ], [ %45, %43 ]
  %48 = tail call i32 @air.mul_hi.u.i32(i32 65535, i32 %9) #4
  %49 = and i32 %48, 7
  %50 = icmp eq i32 %49, 0
  br i1 %50, label %58, label %51

51:                                               ; preds = %46
  %52 = add i32 %47, -1
  %53 = tail call i32 @air.min.u.i32(i32 %52, i32 0) #4
  %54 = and i32 %53, 127
  %55 = zext i32 %54 to i64
  %56 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %55
  %57 = load i32, i32 addrspace(1)* %56, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  br label %58

58:                                               ; preds = %51, %46
  %59 = phi i32 [ %57, %51 ], [ %16, %46 ]
  %60 = tail call float @air.floor.f32(float 2.550000e+02) #4
  %61 = tail call float @air.convert.f.f32.s.i32(i32 %59) #4
  %62 = tail call float @air.fmin.f32(float 0xC0122F7DA0000000, float %61) #4
  %63 = fcmp ugt float %60, %62
  br i1 %63, label %68, label %64

64:                                               ; preds = %58
  %65 = mul i32 %21, %21
  %66 = tail call i32 @air.mul_hi.u.i32(i32 %21, i32 -1) #4
  %67 = sub i32 %65, %66
  br label %71

68:                                               ; preds = %58
  %69 = tail call float @air.clamp.f32(float %23, float 0.000000e+00, float 0x41EFFFFFE0000000) #4
  %70 = tail call i32 @air.convert.u.i32.f.f32(float %69) #4
  br label %71

71:                                               ; preds = %68, %64
  %72 = phi i32 [ %67, %64 ], [ %70, %68 ]
  %73 = tail call i32 @air.max.u.i32(i32 %72, i32 1) #4
  %74 = and i32 %72, 31
  %75 = shl i32 %72, %74
  %76 = or i32 %75, 1
  %77 = urem i32 %73, %76
  br label %91

78:                                               ; preds = %91
  %79 = mul i32 %8, 3
  %80 = zext i32 %79 to i64
  %81 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %80
  store i32 %21, i32 addrspace(1)* %81, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %82 = add i32 %79, 1
  %83 = zext i32 %82 to i64
  %84 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %83
  store i32 %72, i32 addrspace(1)* %84, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %85 = add i32 %79, 2
  %86 = zext i32 %85 to i64
  %87 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %86
  store i32 %97, i32 addrspace(1)* %87, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %88 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %13
  store i32 %59, i32 addrspace(1)* %88, align 4, !tbaa !31, !alias.scope !50, !noalias !51
  %89 = getelementptr inbounds float, float addrspace(1)* %6, i64 %13
  store float %23, float addrspace(1)* %89, align 4, !tbaa !52, !alias.scope !54, !noalias !55
  %90 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %18, half addrspace(1)* %90, align 2, !tbaa !44, !alias.scope !56, !noalias !57
  ret void

91:                                               ; preds = %71, %91
  %92 = phi i32 [ 0, %71 ], [ %98, %91 ]
  %93 = phi i32 [ %21, %71 ], [ %97, %91 ]
  %94 = lshr i32 %93, 1
  %95 = add nuw i32 %94, 31
  %96 = and i32 %95, 31
  %97 = lshr i32 %77, %96
  %98 = add nuw nsw i32 %92, 1
  %99 = icmp eq i32 %98, 7
  br i1 %99, label %78, label %91, !llvm.loop !58
}


declare float @air.convert.f.f32.u.i32(i32) local_unnamed_addr #1


declare float @air.convert.f.f32.s.i32(i32) local_unnamed_addr #1


declare i32 @air.convert.u.i32.f.f32(float) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare float @air.floor.f32(float) local_unnamed_addr #1


declare i32 @air.max.s.i32(i32, i32) local_unnamed_addr #1


declare float @air.fabs.f32(float) local_unnamed_addr #1


declare float @air.clamp.f32(float, float, float) local_unnamed_addr #1


declare i32 @air.mul_hi.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.min.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.fmin.f32(float, float) local_unnamed_addr #1


declare i32 @air.max.u.i32(i32, i32) local_unnamed_addr #1

attributes #0 = { convergent mustprogress nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #1 = { mustprogress nofree nosync nounwind readnone willreturn }
attributes #2 = { convergent mustprogress nounwind willreturn }
attributes #3 = { convergent nounwind willreturn }
attributes #4 = { nounwind readnone willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!9}
!air.compile_options = !{!24, !25, !26}
!llvm.ident = !{!27}
!air.version = !{!28}
!air.language_version = !{!29}
!air.source_file_name = !{!30}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 1, !"wchar_size", i32 4}
!2 = !{i32 7, !"frame-pointer", i32 2}
!3 = !{i32 7, !"air.max_device_buffers", i32 31}
!4 = !{i32 7, !"air.max_constant_buffers", i32 31}
!5 = !{i32 7, !"air.max_threadgroup_buffers", i32 31}
!6 = !{i32 7, !"air.max_textures", i32 128}
!7 = !{i32 7, !"air.max_read_write_textures", i32 8}
!8 = !{i32 7, !"air.max_samplers", i32 16}
!9 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, float addrspace(1)*, half addrspace(1)*, i32 addrspace(1)*, i32 addrspace(1)*, float addrspace(1)*, half addrspace(1)*, i32, i32, i32, i32)* @k, !10, !11}
!10 = !{}
!11 = !{!12, !13, !14, !15, !16, !17, !18, !19, !20, !21, !22, !23}
!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"iu", !"air.arg_unused"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"ii"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"ff", !"air.arg_unused"}
!15 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"hh"}
!16 = !{i32 4, !"air.buffer", !"air.location_index", i32 4, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"ou"}
!17 = !{i32 5, !"air.buffer", !"air.location_index", i32 5, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"oi"}
!18 = !{i32 6, !"air.buffer", !"air.location_index", i32 6, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"of"}
!19 = !{i32 7, !"air.buffer", !"air.location_index", i32 7, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"oh"}
!20 = !{i32 8, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
!21 = !{i32 9, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lid"}
!22 = !{i32 10, !"air.threads_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tgn", !"air.arg_unused"}
!23 = !{i32 11, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane", !"air.arg_unused"}
!24 = !{!"air.compile.denorms_disable"}
!25 = !{!"air.compile.fast_math_disable"}
!26 = !{!"air.compile.framebuffer_fetch_enable"}
!27 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!28 = !{i32 2, i32 9, i32 0}
!29 = !{!"Metal", i32 4, i32 1, i32 0}
!30 = !{!"src_3147b3cbbe058a46fd6bde53.metal"}
!31 = !{!32, !32, i64 0}
!32 = !{!"int", !33, i64 0}
!33 = !{!"omnipotent char", !34, i64 0}
!34 = !{!"Simple C++ TBAA"}
!35 = !{!36}
!36 = distinct !{!36, !37, !"air-alias-scope-arg(1)"}
!37 = distinct !{!37, !"air-alias-scopes(k)"}
!38 = !{!39, !40, !41, !42, !43}
!39 = distinct !{!39, !37, !"air-alias-scope-arg(3)"}
!40 = distinct !{!40, !37, !"air-alias-scope-arg(4)"}
!41 = distinct !{!41, !37, !"air-alias-scope-arg(5)"}
!42 = distinct !{!42, !37, !"air-alias-scope-arg(6)"}
!43 = distinct !{!43, !37, !"air-alias-scope-arg(7)"}
!44 = !{!45, !45, i64 0}
!45 = !{!"half", !33, i64 0}
!46 = !{!39}
!47 = !{!36, !40, !41, !42, !43}
!48 = !{!40}
!49 = !{!36, !39, !41, !42, !43}
!50 = !{!41}
!51 = !{!36, !39, !40, !42, !43}
!52 = !{!53, !53, i64 0}
!53 = !{!"float", !33, i64 0}
!54 = !{!42}
!55 = !{!36, !39, !40, !41, !43}
!56 = !{!43}
!57 = !{!36, !39, !40, !41, !42}
!58 = distinct !{!58, !59}
!59 = !{!"llvm.loop.mustprogress"}
