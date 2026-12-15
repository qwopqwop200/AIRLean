
source_filename = "src_8ad84f41eb67ea5dfd491ba1.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu = internal unnamed_addr addrspace(3) global [256 x i32] undef, align 4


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
  %22 = and i32 %15, 31
  %23 = zext i32 %22 to i64
  %24 = getelementptr inbounds float, float addrspace(1)* %2, i64 %23
  %25 = load float, float addrspace(1)* %24, align 4, !tbaa !48, !alias.scope !50, !noalias !51
  %26 = tail call float @air.ceil.f32(float %25) #3
  %27 = bitcast float %26 to i32
  %28 = and i32 %27, 2147483647
  %29 = icmp ugt i32 %28, 2139095040
  br i1 %29, label %34, label %30

30:                                               ; preds = %12
  %31 = tail call float @air.sign.f32(float %19) #3
  %32 = tail call float @air.clamp.f32(float %31, float 0xC1E0000000000000, float 0x41DFFFFFE0000000) #3
  %33 = tail call i32 @air.convert.s.i32.f.f32(float %32) #3
  br label %34

34:                                               ; preds = %12, %30
  %35 = phi i32 [ %33, %30 ], [ 0, %12 ]
  %36 = fptrunc float %19 to bfloat
  %37 = fmul bfloat %36, %36
  %38 = fpext bfloat %37 to float
  %39 = fmul float %38, 7.500000e-01
  %40 = tail call float @air.round.f32(float %39) #3
  %41 = trunc i32 %11 to i16
  %42 = add i16 %41, 9
  %43 = and i16 %42, 31
  %44 = tail call float @air.simd_shuffle.f32(float %19, i16 %43) #4
  %45 = tail call i32 @air.simd_sum.u.i32(i32 %15) #4
  %46 = tail call i32 @air.max.s.i32(i32 %35, i32 %35) #3
  %47 = icmp slt i32 %46, 1
  %48 = mul i32 %45, %9
  %49 = and i32 %48, 65535
  %50 = select i1 %47, i32 %9, i32 %49
  %51 = zext i32 %9 to i64
  %52 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %51
  store i32 %50, i32 addrspace(3)* %52, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %53 = add i32 %9, 33
  %54 = urem i32 %53, %10
  %55 = zext i32 %54 to i64
  %56 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %55
  %57 = load i32, i32 addrspace(3)* %56, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %58 = add i16 %41, 23
  %59 = and i16 %58, 31
  %60 = freeze float %44
  %61 = tail call float @air.simd_shuffle.f32(float %60, i16 %59) #4
  %62 = and i32 %57, 31
  %63 = zext i32 %62 to i64
  %64 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %63
  %65 = load i32, i32 addrspace(1)* %64, align 4, !tbaa !31, !alias.scope !46, !noalias !47
  %66 = tail call i32 @air.min.s.i32(i32 %17, i32 %35) #3
  %67 = tail call i32 @air.max.s.i32(i32 %65, i32 %66) #3
  %68 = tail call i32 @air.min.s.i32(i32 %35, i32 %17) #3
  %69 = icmp sgt i32 %67, %68
  br i1 %69, label %70, label %76

70:                                               ; preds = %34
  %71 = or i32 %9, 1
  %72 = shl i32 65535, %62
  %73 = or i32 %72, 1
  %74 = udiv i32 %17, %73
  %75 = urem i32 %74, %71
  br label %76

76:                                               ; preds = %34, %70
  %77 = phi i32 [ %75, %70 ], [ 1, %34 ]
  %78 = and i32 %77, 65535
  %79 = and i32 %77, 65534
  %80 = or i32 %79, 1
  %81 = urem i32 %78, %80
  %82 = tail call i32 @air.clz.i32(i32 %81, i1 false) #3
  store i32 %82, i32 addrspace(3)* %52, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %83 = add i32 %9, 32
  %84 = urem i32 %83, %10
  %85 = zext i32 %84 to i64
  %86 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %85
  %87 = load i32, i32 addrspace(3)* %86, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %88 = tail call i32 @air.max.s.i32(i32 %17, i32 %35) #3
  %89 = and i32 %88, %35
  %90 = icmp slt i32 %89, %17
  br i1 %90, label %91, label %100

91:                                               ; preds = %76
  %92 = tail call i32 @air.mad_sat.u.i32(i32 %9, i32 -1, i32 65535) #3
  %93 = trunc i32 %92 to i16
  %94 = tail call half @air.convert.f.f16.s.i16(i16 %93) #3
  %95 = tail call i32 @air.rotate.i32(i32 %9, i32 31) #3
  %96 = trunc i32 %95 to i16
  %97 = tail call half @air.convert.f.f16.s.i16(i16 %96) #3
  %98 = tail call half @air.fmin.f16(half %97, half 0xH4100) #3
  %99 = tail call half @air.clamp.f16(half %94, half %98, half 0xH4100) #3
  br label %102

100:                                              ; preds = %76
  %101 = tail call float @air.ceil.f32(float %61) #3
  br label %102

102:                                              ; preds = %100, %91
  %103 = phi half [ %99, %91 ], [ %21, %100 ]
  %104 = phi float [ %40, %91 ], [ %101, %100 ]
  %105 = mul i32 %8, 3
  %106 = zext i32 %105 to i64
  %107 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %106
  store i32 %87, i32 addrspace(1)* %107, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %108 = add i32 %105, 1
  %109 = zext i32 %108 to i64
  %110 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %109
  store i32 %9, i32 addrspace(1)* %110, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %111 = add i32 %105, 2
  %112 = zext i32 %111 to i64
  %113 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %112
  store i32 %77, i32 addrspace(1)* %113, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %114 = shl i32 %8, 1
  %115 = zext i32 %114 to i64
  %116 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %115
  store i32 %17, i32 addrspace(1)* %116, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %117 = or i32 %114, 1
  %118 = zext i32 %117 to i64
  %119 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %118
  store i32 %35, i32 addrspace(1)* %119, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %120 = getelementptr inbounds float, float addrspace(1)* %6, i64 %115
  store float 0.000000e+00, float addrspace(1)* %120, align 4, !tbaa !48, !alias.scope !60, !noalias !61
  %121 = getelementptr inbounds float, float addrspace(1)* %6, i64 %118
  store float %104, float addrspace(1)* %121, align 4, !tbaa !48, !alias.scope !60, !noalias !61
  %122 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %103, half addrspace(1)* %122, align 2, !tbaa !52, !alias.scope !62, !noalias !63
  ret void
}


declare i32 @air.convert.s.i32.f.f32(float) local_unnamed_addr #1


declare half @air.convert.f.f16.s.i16(i16) local_unnamed_addr #1


declare float @air.clamp.f32(float, float, float) local_unnamed_addr #1


declare float @air.ceil.f32(float) local_unnamed_addr #1


declare float @air.sign.f32(float) local_unnamed_addr #1


declare float @air.round.f32(float) local_unnamed_addr #1


declare i32 @air.max.s.i32(i32, i32) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare i32 @air.min.s.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.clz.i32(i32, i1) local_unnamed_addr #1


declare half @air.clamp.f16(half, half, half) local_unnamed_addr #1


declare i32 @air.mad_sat.u.i32(i32, i32, i32) local_unnamed_addr #1


declare half @air.fmin.f16(half, half) local_unnamed_addr #1


declare i32 @air.rotate.i32(i32, i32) local_unnamed_addr #1


declare float @air.simd_shuffle.f32(float, i16) local_unnamed_addr #2


declare i32 @air.simd_sum.u.i32(i32) local_unnamed_addr #2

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
!22 = !{i32 10, !"air.threads_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tgn"}
!23 = !{i32 11, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane"}
!24 = !{!"air.compile.denorms_disable"}
!25 = !{!"air.compile.fast_math_disable"}
!26 = !{!"air.compile.framebuffer_fetch_enable"}
!27 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!28 = !{i32 2, i32 9, i32 0}
!29 = !{!"Metal", i32 4, i32 1, i32 0}
!30 = !{!"src_8ad84f41eb67ea5dfd491ba1.metal"}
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
