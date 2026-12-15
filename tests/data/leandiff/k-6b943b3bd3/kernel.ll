
source_filename = "src_0fc5badb3278edd342df4f26.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu = internal unnamed_addr addrspace(3) global [256 x i32] undef, align 4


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
  %23 = tail call i32 @air.max.u.i32(i32 %15, i32 -1) #3
  %24 = and i32 %16, 31
  %25 = lshr i32 %16, %24
  %26 = add i32 %23, %25
  %27 = zext i32 %9 to i64
  %28 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %27
  store i32 %26, i32 addrspace(3)* %28, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %29 = tail call i32 @air.mul_hi.u.i32(i32 %16, i32 0) #3
  %30 = and i32 %29, 63
  %31 = zext i32 %30 to i64
  %32 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %31
  %33 = load i32, i32 addrspace(1)* %32, align 4, !tbaa !31, !alias.scope !46, !noalias !47
  %34 = tail call float @air.fabs.f32(float %20) #3
  %35 = fdiv float %34, 0x3FDA3E1280000000
  %36 = tail call float @air.fabs.f32(float %35) #3
  %37 = trunc i32 %11 to i16
  %38 = add i16 %37, 5
  %39 = and i16 %38, 31
  %40 = freeze float %36
  %41 = tail call float @air.simd_shuffle.f32(float %40, i16 %39) #4
  %42 = fadd half %22, %22
  %43 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 62
  %44 = load i32, i32 addrspace(1)* %43, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  store i32 %44, i32 addrspace(3)* %28, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %45 = add i32 %9, 13
  %46 = urem i32 %45, %10
  %47 = zext i32 %46 to i64
  %48 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %47
  %49 = load i32, i32 addrspace(3)* %48, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %50 = tail call float @air.rint.f32(float %41) #3
  %51 = tail call float @air.fabs.f32(float %50) #3
  %52 = tail call float @air.sqrt.f32(float %51) #3
  %53 = bitcast float %52 to i32
  %54 = and i32 %53, 2147483647
  %55 = icmp ugt i32 %54, 2139095040
  br i1 %55, label %59, label %56

56:                                               ; preds = %12
  %57 = tail call float @air.clamp.f32(float 2.550000e+02, float 0xC1E0000000000000, float 0x41DFFFFFE0000000) #3
  %58 = tail call i32 @air.convert.s.i32.f.f32(float %57) #3
  br label %59

59:                                               ; preds = %12, %56
  %60 = phi i32 [ %58, %56 ], [ 0, %12 ]
  %61 = bitcast float %41 to i32
  %62 = and i32 %61, 2147483647
  %63 = icmp ugt i32 %62, 2139095040
  br label %64

64:                                               ; preds = %78, %59
  %65 = phi i32 [ %9, %59 ], [ %80, %78 ]
  %66 = phi i32 [ 0, %59 ], [ %81, %78 ]
  br i1 %63, label %70, label %67

67:                                               ; preds = %64
  %68 = tail call float @air.clamp.f32(float %41, float 0.000000e+00, float 0x41EFFFFFE0000000) #3
  %69 = tail call i32 @air.convert.u.i32.f.f32(float %68) #3
  br label %70

70:                                               ; preds = %64, %67
  %71 = phi i32 [ %69, %67 ], [ 0, %64 ]
  %72 = xor i32 %71, %49
  %73 = and i32 %72, 7
  %74 = icmp ult i32 %66, %73
  br i1 %74, label %78, label %75

75:                                               ; preds = %70
  %76 = and i32 %65, 7
  %77 = icmp eq i32 %76, 0
  br i1 %77, label %82, label %112

78:                                               ; preds = %70
  %79 = tail call i32 @air.popcount.i32(i32 %65) #3
  %80 = tail call i32 @air.mul_hi.u.i32(i32 0, i32 %79) #3
  %81 = add nuw nsw i32 %66, 1
  br label %64, !llvm.loop !56

82:                                               ; preds = %112, %75
  %83 = phi half [ %42, %75 ], [ %117, %112 ]
  %84 = icmp sgt i32 %18, %33
  %85 = select i1 %84, i32 1, i32 %16
  %86 = fptrunc float %41 to half
  %87 = tail call half @air.fmin.f16(half %83, half %86) #3
  %88 = fmul half %83, %86
  %89 = tail call half @air.fmax.f16(half %87, half %88) #3
  %90 = or i32 %49, 1
  %91 = udiv i32 %85, %90
  %92 = tail call i32 @air.popcount.i32(i32 %91) #3
  %93 = tail call i32 @air.min.u.i32(i32 %65, i32 1) #3
  %94 = mul i32 %93, %92
  %95 = mul i32 %8, 3
  %96 = zext i32 %95 to i64
  %97 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %96
  store i32 %49, i32 addrspace(1)* %97, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %98 = add i32 %95, 1
  %99 = zext i32 %98 to i64
  %100 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %99
  store i32 %94, i32 addrspace(1)* %100, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %101 = add i32 %95, 2
  %102 = zext i32 %101 to i64
  %103 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %102
  store i32 %85, i32 addrspace(1)* %103, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %104 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %13
  store i32 %60, i32 addrspace(1)* %104, align 4, !tbaa !31, !alias.scope !60, !noalias !61
  %105 = getelementptr inbounds float, float addrspace(1)* %6, i64 %13
  store float %41, float addrspace(1)* %105, align 4, !tbaa !48, !alias.scope !62, !noalias !63
  %106 = shl i32 %8, 1
  %107 = zext i32 %106 to i64
  %108 = getelementptr inbounds half, half addrspace(1)* %7, i64 %107
  store half %83, half addrspace(1)* %108, align 2, !tbaa !52, !alias.scope !64, !noalias !65
  %109 = or i32 %106, 1
  %110 = zext i32 %109 to i64
  %111 = getelementptr inbounds half, half addrspace(1)* %7, i64 %110
  store half %89, half addrspace(1)* %111, align 2, !tbaa !52, !alias.scope !64, !noalias !65
  ret void

112:                                              ; preds = %75, %112
  %113 = phi i32 [ %118, %112 ], [ 0, %75 ]
  %114 = phi half [ %117, %112 ], [ %42, %75 ]
  %115 = tail call half @air.fmax.f16(half %114, half %114) #3
  %116 = fadd half %115, 0xH7BFF
  %117 = tail call half @air.fmax.f16(half %116, half %114) #3
  %118 = add nuw nsw i32 %113, 1
  %119 = icmp eq i32 %118, %76
  br i1 %119, label %82, label %112, !llvm.loop !66
}


declare i32 @air.convert.u.i32.f.f32(float) local_unnamed_addr #1


declare i32 @air.convert.s.i32.f.f32(float) local_unnamed_addr #1


declare i32 @air.max.u.i32(i32, i32) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare i32 @air.mul_hi.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.fabs.f32(float) local_unnamed_addr #1


declare float @air.clamp.f32(float, float, float) local_unnamed_addr #1


declare float @air.sqrt.f32(float) local_unnamed_addr #1


declare float @air.rint.f32(float) local_unnamed_addr #1


declare i32 @air.popcount.i32(i32) local_unnamed_addr #1


declare half @air.fmax.f16(half, half) local_unnamed_addr #1


declare half @air.fmin.f16(half, half) local_unnamed_addr #1


declare i32 @air.min.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.simd_shuffle.f32(float, i16) local_unnamed_addr #2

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
!22 = !{i32 10, !"air.threads_per_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"tgn"}
!23 = !{i32 11, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane"}
!24 = !{!"air.compile.denorms_disable"}
!25 = !{!"air.compile.fast_math_disable"}
!26 = !{!"air.compile.framebuffer_fetch_enable"}
!27 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!28 = !{i32 2, i32 9, i32 0}
!29 = !{!"Metal", i32 4, i32 1, i32 0}
!30 = !{!"src_0fc5badb3278edd342df4f26.metal"}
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
!66 = distinct !{!66, !57}
