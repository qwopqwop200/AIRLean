
source_filename = "src_4d585c88a052f48d94308399.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu = internal unnamed_addr addrspace(3) global [256 x i32] undef, align 4


define void @k(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %13
  %15 = load i32, i32 addrspace(1)* %14, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %16 = getelementptr inbounds float, float addrspace(1)* %2, i64 %13
  %17 = load float, float addrspace(1)* %16, align 4, !tbaa !46, !alias.scope !48, !noalias !49
  %18 = getelementptr inbounds half, half addrspace(1)* %3, i64 %13
  %19 = load half, half addrspace(1)* %18, align 2, !tbaa !50, !alias.scope !52, !noalias !53
  %20 = tail call i32 @air.max.s.i32(i32 %15, i32 %15) #3
  %21 = and i32 %20, %15
  %22 = tail call i32 @air.popcount.i32(i32 780727661) #3
  %23 = tail call i32 @air.min.s.i32(i32 %22, i32 %21) #3
  %24 = tail call float @air.fmin.f32(float %17, float -3.250000e+00) #3
  %25 = tail call float @air.fabs.f32(float %17) #3
  %26 = tail call float @air.sqrt.f32(float %25) #3
  %27 = fmul float %24, %26
  %28 = tail call i32 @air.popcount.i32(i32 255) #3
  %29 = and i32 %28, 63
  %30 = zext i32 %29 to i64
  %31 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %30
  %32 = load i32, i32 addrspace(1)* %31, align 4, !tbaa !31, !alias.scope !54, !noalias !55
  %33 = and i32 %32, 7
  %34 = icmp eq i32 %33, 0
  br i1 %34, label %37, label %35

35:                                               ; preds = %12
  %36 = tail call float @air.convert.f.f32.s.i32(i32 %23) #3
  br label %37

37:                                               ; preds = %35, %12
  %38 = phi float [ %36, %35 ], [ %27, %12 ]
  %39 = freeze i32 %23
  %40 = tail call i32 @air.simd_shuffle_xor.s.i32(i32 %39, i16 2) #4
  %41 = zext i32 %9 to i64
  %42 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %41
  store i32 0, i32 addrspace(3)* %42, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %43 = add i32 %9, 59
  %44 = urem i32 %43, %10
  %45 = zext i32 %44 to i64
  %46 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %45
  %47 = load i32, i32 addrspace(3)* %46, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %48 = mul i32 %8, 3
  %49 = zext i32 %48 to i64
  %50 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %49
  store i32 %47, i32 addrspace(1)* %50, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %51 = add i32 %48, 1
  %52 = zext i32 %51 to i64
  %53 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %52
  store i32 %47, i32 addrspace(1)* %53, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %54 = add i32 %48, 2
  %55 = zext i32 %54 to i64
  %56 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %55
  store i32 %39, i32 addrspace(1)* %56, align 4, !tbaa !31, !alias.scope !56, !noalias !57
  %57 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %13
  store i32 %40, i32 addrspace(1)* %57, align 4, !tbaa !31, !alias.scope !58, !noalias !59
  %58 = getelementptr inbounds float, float addrspace(1)* %6, i64 %13
  store float %38, float addrspace(1)* %58, align 4, !tbaa !46, !alias.scope !60, !noalias !61
  %59 = shl i32 %8, 1
  %60 = zext i32 %59 to i64
  %61 = getelementptr inbounds half, half addrspace(1)* %7, i64 %60
  store half %19, half addrspace(1)* %61, align 2, !tbaa !50, !alias.scope !62, !noalias !63
  %62 = or i32 %59, 1
  %63 = zext i32 %62 to i64
  %64 = getelementptr inbounds half, half addrspace(1)* %7, i64 %63
  store half %19, half addrspace(1)* %64, align 2, !tbaa !50, !alias.scope !62, !noalias !63
  ret void
}


declare float @air.convert.f.f32.s.i32(i32) local_unnamed_addr #1


declare i32 @air.min.s.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.popcount.i32(i32) local_unnamed_addr #1


declare i32 @air.max.s.i32(i32, i32) local_unnamed_addr #1


declare float @air.fmin.f32(float, float) local_unnamed_addr #1


declare float @air.sqrt.f32(float) local_unnamed_addr #1


declare float @air.fabs.f32(float) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare i32 @air.simd_shuffle_xor.s.i32(i32, i16) local_unnamed_addr #2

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
!23 = !{i32 11, !"air.thread_index_in_simdgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lane", !"air.arg_unused"}
!24 = !{!"air.compile.denorms_disable"}
!25 = !{!"air.compile.fast_math_disable"}
!26 = !{!"air.compile.framebuffer_fetch_enable"}
!27 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!28 = !{i32 2, i32 9, i32 0}
!29 = !{!"Metal", i32 4, i32 1, i32 0}
!30 = !{!"src_4d585c88a052f48d94308399.metal"}
!31 = !{!32, !32, i64 0}
!32 = !{!"int", !33, i64 0}
!33 = !{!"omnipotent char", !34, i64 0}
!34 = !{!"Simple C++ TBAA"}
!35 = !{!36}
!36 = distinct !{!36, !37, !"air-alias-scope-arg(1)"}
!37 = distinct !{!37, !"air-alias-scopes(k)"}
!38 = !{!39, !40, !41, !42, !43, !44, !45}
!39 = distinct !{!39, !37, !"air-alias-scope-arg(0)"}
!40 = distinct !{!40, !37, !"air-alias-scope-arg(2)"}
!41 = distinct !{!41, !37, !"air-alias-scope-arg(3)"}
!42 = distinct !{!42, !37, !"air-alias-scope-arg(4)"}
!43 = distinct !{!43, !37, !"air-alias-scope-arg(5)"}
!44 = distinct !{!44, !37, !"air-alias-scope-arg(6)"}
!45 = distinct !{!45, !37, !"air-alias-scope-arg(7)"}
!46 = !{!47, !47, i64 0}
!47 = !{!"float", !33, i64 0}
!48 = !{!40}
!49 = !{!39, !36, !41, !42, !43, !44, !45}
!50 = !{!51, !51, i64 0}
!51 = !{!"half", !33, i64 0}
!52 = !{!41}
!53 = !{!39, !36, !40, !42, !43, !44, !45}
!54 = !{!39}
!55 = !{!36, !40, !41, !42, !43, !44, !45}
!56 = !{!42}
!57 = !{!39, !36, !40, !41, !43, !44, !45}
!58 = !{!43}
!59 = !{!39, !36, !40, !41, !42, !44, !45}
!60 = !{!44}
!61 = !{!39, !36, !40, !41, !42, !43, !45}
!62 = !{!45}
!63 = !{!39, !36, !40, !41, !42, !43, !44}
