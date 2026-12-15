
source_filename = "src_a739ae74a9fab744d6123411.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"


define void @k(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %13
  %15 = load i32, i32 addrspace(1)* %14, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %16 = mul i32 %8, -1640531535
  %17 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %13
  %18 = load i32, i32 addrspace(1)* %17, align 4, !tbaa !31, !alias.scope !46, !noalias !47
  %19 = getelementptr inbounds float, float addrspace(1)* %2, i64 %13
  %20 = load float, float addrspace(1)* %19, align 4, !tbaa !48, !alias.scope !50, !noalias !51
  %21 = getelementptr inbounds half, half addrspace(1)* %3, i64 %13
  %22 = load half, half addrspace(1)* %21, align 2, !tbaa !52, !alias.scope !54, !noalias !55
  %23 = tail call i32 @air.popcount.i32(i32 %15) #3
  %24 = and i32 %23, 7
  %25 = icmp eq i32 %24, 0
  br i1 %25, label %26, label %31

26:                                               ; preds = %31, %12
  %27 = phi float [ %20, %12 ], [ %37, %31 ]
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %28 = tail call i32 @air.simd_sum.u.i32(i32 %16) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %29 = tail call float @air.floor.f32(float 2.550000e+02) #3
  %30 = fcmp oeq float %27, %29
  br i1 %30, label %40, label %49

31:                                               ; preds = %12, %31
  %32 = phi i32 [ %38, %31 ], [ 0, %12 ]
  %33 = phi float [ %37, %31 ], [ %20, %12 ]
  %34 = tail call float @air.fmin.f32(float 0x40178518C0000000, float %33) #3
  %35 = fsub float %33, %33
  %36 = fmul float %34, %35
  %37 = tail call float @air.floor.f32(float %36) #3
  %38 = add nuw nsw i32 %32, 1
  %39 = icmp eq i32 %38, %24
  br i1 %39, label %26, label %31, !llvm.loop !56

40:                                               ; preds = %26
  %41 = mul i32 %28, %16
  %42 = or i32 %16, 1
  %43 = urem i32 %16, %42
  %44 = or i32 %43, %41
  %45 = tail call i32 @air.min.u.i32(i32 %28, i32 %16) #3
  %46 = xor i32 %45, %28
  %47 = and i32 %46, 31
  %48 = lshr i32 %44, %47
  br label %54

49:                                               ; preds = %26
  %50 = tail call i32 @air.max.u.i32(i32 -1, i32 %16) #3
  %51 = tail call i32 @air.min.u.i32(i32 %50, i32 %16) #3
  %52 = and i32 %51, 31
  %53 = ashr i32 %18, %52
  br label %54

54:                                               ; preds = %49, %40
  %55 = phi i32 [ %18, %40 ], [ %53, %49 ]
  %56 = phi i32 [ %48, %40 ], [ %16, %49 ]
  %57 = tail call i32 @air.max.u.i32(i32 %9, i32 0) #3
  %58 = sub i32 %18, %57
  %59 = or i32 %18, 1
  %60 = urem i32 %58, %59
  %61 = tail call float @air.convert.f.f32.u.i32(i32 %60) #3
  %62 = tail call float @air.rint.f32(float %61) #3
  %63 = fdiv float %62, %27
  %64 = fadd float %27, %63
  %65 = fneg float %64
  %66 = tail call float @air.convert.f.f32.s.i32(i32 %18) #3
  %67 = fsub float %63, %63
  %68 = tail call float @air.fma.f32(float %65, float %66, float %67) #3
  %69 = mul i32 %8, 3
  %70 = zext i32 %69 to i64
  %71 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %70
  store i32 %56, i32 addrspace(1)* %71, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %72 = add i32 %69, 1
  %73 = zext i32 %72 to i64
  %74 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %73
  store i32 %28, i32 addrspace(1)* %74, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %75 = add i32 %69, 2
  %76 = zext i32 %75 to i64
  %77 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %76
  store i32 %16, i32 addrspace(1)* %77, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %78 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %13
  store i32 %55, i32 addrspace(1)* %78, align 4, !tbaa !31, !alias.scope !60, !noalias !61
  %79 = getelementptr inbounds float, float addrspace(1)* %6, i64 %70
  store float %27, float addrspace(1)* %79, align 4, !tbaa !48, !alias.scope !62, !noalias !63
  %80 = getelementptr inbounds float, float addrspace(1)* %6, i64 %73
  store float %63, float addrspace(1)* %80, align 4, !tbaa !48, !alias.scope !62, !noalias !63
  %81 = getelementptr inbounds float, float addrspace(1)* %6, i64 %76
  store float %68, float addrspace(1)* %81, align 4, !tbaa !48, !alias.scope !62, !noalias !63
  %82 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %22, half addrspace(1)* %82, align 2, !tbaa !52, !alias.scope !64, !noalias !65
  ret void
}


declare float @air.convert.f.f32.u.i32(i32) local_unnamed_addr #1


declare float @air.convert.f.f32.s.i32(i32) local_unnamed_addr #1


declare i32 @air.popcount.i32(i32) local_unnamed_addr #1


declare float @air.floor.f32(float) local_unnamed_addr #1


declare float @air.fmin.f32(float, float) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare i32 @air.max.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.rint.f32(float) local_unnamed_addr #1


declare float @air.fma.f32(float, float, float) local_unnamed_addr #1


declare i32 @air.min.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.simd_sum.u.i32(i32) local_unnamed_addr #2

attributes #0 = { convergent mustprogress nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #1 = { mustprogress nofree nosync nounwind readnone willreturn }
attributes #2 = { convergent mustprogress nounwind willreturn }
attributes #3 = { nounwind readnone willreturn }
attributes #4 = { convergent nounwind willreturn }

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
!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"iu"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"ii"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"ff"}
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
!30 = !{!"src_a739ae74a9fab744d6123411.metal"}
!31 = !{!32, !32, i64 0}
!32 = !{!"int", !33, i64 0}
!33 = !{!"omnipotent char", !34, i64 0}
!34 = !{!"Simple C++ TBAA"}
!35 = !{!36}
!36 = distinct !{!36, !37, !"air-alias-scope-arg(0)"}
!37 = distinct !{!37, !"air-alias-scopes(k)"}
!38 = !{!39, !40, !41, !42, !43, !44, !45}
!39 = distinct !{!39, !37, !"air-alias-scope-arg(1)"}
!40 = distinct !{!40, !37, !"air-alias-scope-arg(2)"}
!41 = distinct !{!41, !37, !"air-alias-scope-arg(3)"}
!42 = distinct !{!42, !37, !"air-alias-scope-arg(4)"}
!43 = distinct !{!43, !37, !"air-alias-scope-arg(5)"}
!44 = distinct !{!44, !37, !"air-alias-scope-arg(6)"}
!45 = distinct !{!45, !37, !"air-alias-scope-arg(7)"}
!46 = !{!39}
!47 = !{!36, !40, !41, !42, !43, !44, !45}
!48 = !{!49, !49, i64 0}
!49 = !{!"float", !33, i64 0}
!50 = !{!40}
!51 = !{!36, !39, !41, !42, !43, !44, !45}
!52 = !{!53, !53, i64 0}
!53 = !{!"half", !33, i64 0}
!54 = !{!41}
!55 = !{!36, !39, !40, !42, !43, !44, !45}
!56 = distinct !{!56, !57}
!57 = !{!"llvm.loop.mustprogress"}
!58 = !{!42}
!59 = !{!36, !39, !40, !41, !43, !44, !45}
!60 = !{!43}
!61 = !{!36, !39, !40, !41, !42, !44, !45}
!62 = !{!44}
!63 = !{!36, !39, !40, !41, !42, !43, !45}
!64 = !{!45}
!65 = !{!36, !39, !40, !41, !42, !43, !44}
