
source_filename = "src_4834978299bb16f2c5fa2156.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"


define void @k(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %13
  %15 = load i32, i32 addrspace(1)* %14, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %16 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %13
  %17 = load i32, i32 addrspace(1)* %16, align 4, !tbaa !31, !alias.scope !46, !noalias !47
  %18 = getelementptr inbounds float, float addrspace(1)* %2, i64 %13
  %19 = load float, float addrspace(1)* %18, align 4, !tbaa !48, !alias.scope !50, !noalias !51
  %20 = getelementptr inbounds half, half addrspace(1)* %3, i64 %13
  %21 = load half, half addrspace(1)* %20, align 2, !tbaa !52, !alias.scope !54, !noalias !55
  %22 = tail call i32 @air.max.s.i32(i32 %17, i32 %17) #3
  %23 = and i32 %15, 31
  %24 = ashr i32 %22, %23
  %25 = trunc i32 %11 to i16
  %26 = add i16 %25, 11
  %27 = and i16 %26, 31
  %28 = freeze i32 %24
  %29 = tail call i32 @air.simd_shuffle.s.i32(i32 %28, i16 %27) #4
  %30 = zext i32 %9 to i64
  %31 = shl nuw i64 %30, 32
  %32 = tail call float @air.fract.f32(float %19) #3
  %33 = tail call float @air.sign.f32(float %32) #3
  %34 = freeze float %33
  %35 = bitcast float %34 to i32
  %36 = and i32 %35, -4096
  %37 = bitcast i32 %36 to float
  %38 = tail call float @air.simd_shuffle_xor.f32(float %37, i16 18) #4
  %39 = tail call i32 @air.sub_sat.u.i32(i32 3601, i32 0) #3
  %40 = shl i32 %39, 16
  %41 = ashr exact i32 %40, 16
  %42 = and i32 %9, 15
  %43 = ashr i32 %41, %42
  %44 = icmp eq i32 %43, 0
  br i1 %44, label %45, label %56

45:                                               ; preds = %12
  %46 = and i32 %9, 16777215
  %47 = tail call i32 @air.sub_sat.u.i32(i32 9362, i32 0) #3
  %48 = and i32 %47, 16777215
  %49 = and i32 %9, 31
  %50 = lshr i32 %9, %49
  %51 = or i64 %31, 1
  %52 = udiv i64 %51, 3601
  %53 = trunc i64 %52 to i32
  %54 = tail call i32 @air.max.u.i32(i32 %50, i32 %53) #3
  %55 = tail call i32 @air.mad24.u.i32(i32 %46, i32 %48, i32 %54) #3
  br label %56

56:                                               ; preds = %12, %45
  %57 = phi i32 [ %55, %45 ], [ 3601, %12 ]
  %58 = tail call float @air.fract.f32(float %38) #3
  %59 = fcmp une float %58, -3.250000e+00
  br i1 %59, label %60, label %71

60:                                               ; preds = %56
  %61 = tail call i32 @air.max.u.i32(i32 65535, i32 %9) #3
  %62 = and i32 %61, 31
  %63 = ashr i32 %29, %62
  %64 = and i32 %9, 31
  %65 = tail call i32 @air.rotate.i32(i32 %57, i32 %64) #3
  %66 = and i32 %65, 31
  %67 = zext i32 %66 to i64
  %68 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %67
  %69 = load i32, i32 addrspace(1)* %68, align 4, !tbaa !31, !alias.scope !46, !noalias !47
  %70 = and i32 %63, %69
  br label %83

71:                                               ; preds = %56
  %72 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 1
  %73 = load i32, i32 addrspace(1)* %72, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %74 = and i32 %9, 16777215
  %75 = tail call i32 @air.mad24.u.i32(i32 65535, i32 %74, i32 %57) #3
  %76 = and i32 %9, 31
  %77 = tail call i32 @air.rotate.i32(i32 0, i32 %76) #3
  %78 = or i64 %31, %30
  %79 = udiv i64 %78, 4294967295
  %80 = trunc i64 %79 to i32
  %81 = tail call i32 @air.mad_sat.u.i32(i32 %75, i32 %77, i32 %80) #3
  %82 = mul i32 %81, %73
  br label %83

83:                                               ; preds = %71, %60
  %84 = phi i32 [ %70, %60 ], [ %29, %71 ]
  %85 = phi i32 [ %57, %60 ], [ %82, %71 ]
  %86 = fadd half %21, %21
  %87 = fmul half %21, %21
  %88 = tail call half @air.fmin.f16(half %87, half 0xH4100) #3
  %89 = tail call half @air.clamp.f16(half %86, half %88, half 0xH4100) #3
  %90 = fmul half %21, %89
  %91 = mul i32 %8, 3
  %92 = zext i32 %91 to i64
  %93 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %92
  store i32 3601, i32 addrspace(1)* %93, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %94 = add i32 %91, 1
  %95 = zext i32 %94 to i64
  %96 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %95
  store i32 %9, i32 addrspace(1)* %96, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %97 = add i32 %91, 2
  %98 = zext i32 %97 to i64
  %99 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %98
  store i32 %85, i32 addrspace(1)* %99, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %100 = shl i32 %8, 1
  %101 = zext i32 %100 to i64
  %102 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %101
  store i32 %84, i32 addrspace(1)* %102, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %103 = or i32 %100, 1
  %104 = zext i32 %103 to i64
  %105 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %104
  store i32 %29, i32 addrspace(1)* %105, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %106 = getelementptr inbounds float, float addrspace(1)* %6, i64 %13
  store float %38, float addrspace(1)* %106, align 4, !tbaa !48, !alias.scope !60, !noalias !61
  %107 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %90, half addrspace(1)* %107, align 2, !tbaa !52, !alias.scope !62, !noalias !63
  ret void
}


declare i32 @air.max.s.i32(i32, i32) local_unnamed_addr #1


declare half @air.clamp.f16(half, half, half) local_unnamed_addr #1


declare half @air.fmin.f16(half, half) local_unnamed_addr #1


declare float @air.sign.f32(float) local_unnamed_addr #1


declare float @air.fract.f32(float) local_unnamed_addr #1


declare i32 @air.sub_sat.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.mad24.u.i32(i32, i32, i32) local_unnamed_addr #1


declare i32 @air.max.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.rotate.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.mad_sat.u.i32(i32, i32, i32) local_unnamed_addr #1


declare i32 @air.simd_shuffle.s.i32(i32, i16) local_unnamed_addr #2


declare float @air.simd_shuffle_xor.f32(float, i16) local_unnamed_addr #2

attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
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
!23 = !{i32 11, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane"}
!24 = !{!"air.compile.denorms_disable"}
!25 = !{!"air.compile.fast_math_disable"}
!26 = !{!"air.compile.framebuffer_fetch_enable"}
!27 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!28 = !{i32 2, i32 9, i32 0}
!29 = !{!"Metal", i32 4, i32 1, i32 0}
!30 = !{!"src_4834978299bb16f2c5fa2156.metal"}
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
!56 = !{!42}
!57 = !{!36, !39, !40, !41, !43, !44, !45}
!58 = !{!43}
!59 = !{!36, !39, !40, !41, !42, !44, !45}
!60 = !{!44}
!61 = !{!36, !39, !40, !41, !42, !43, !45}
!62 = !{!45}
!63 = !{!36, !39, !40, !41, !42, !43, !44}
