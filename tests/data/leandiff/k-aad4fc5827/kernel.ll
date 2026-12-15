
source_filename = "src_572b2bda374762ef616b1976.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu = internal unnamed_addr addrspace(3) global [256 x i32] undef, align 4


define void @k(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readnone "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readnone "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %13
  %15 = load i32, i32 addrspace(1)* %14, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %16 = getelementptr inbounds half, half addrspace(1)* %3, i64 %13
  %17 = load half, half addrspace(1)* %16, align 2, !tbaa !44, !alias.scope !46, !noalias !47
  %18 = zext i32 %9 to i64
  %19 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %18
  store i32 65535, i32 addrspace(3)* %19, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  %20 = add i32 %9, 11
  %21 = urem i32 %20, %10
  %22 = zext i32 %21 to i64
  %23 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %22
  %24 = load i32, i32 addrspace(3)* %23, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #3
  %25 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 63
  %26 = load i32, i32 addrspace(1)* %25, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %27 = mul i32 %8, -1640531535
  %28 = or i32 %27, 1
  %29 = urem i32 %9, %28
  %30 = and i32 %29, %24
  %31 = tail call float @air.convert.f.f32.u.i32(i32 %30) #4
  %32 = icmp ugt i32 %24, -1492516772
  %33 = zext i1 %32 to i32
  %34 = and i32 %26, %33
  %35 = or i32 %24, 1
  %36 = urem i32 %34, %35
  %37 = tail call i32 @air.min.u.i32(i32 %15, i32 %15) #4
  %38 = tail call float @air.fma.f32(float 1.000000e+00, float 6.550400e+04, float %31) #4
  %39 = tail call float @air.fma.f32(float 1.000000e+00, float 1.000000e+00, float 0x39B4484C00000000) #4
  %40 = fmul float %38, %39
  %41 = tail call float @air.floor.f32(float %40) #4
  %42 = tail call i32 @air.max.u.i32(i32 %24, i32 255) #4
  %43 = tail call float @air.convert.f.f32.u.i32(i32 %42) #4
  %44 = tail call float @air.fma.f32(float 6.550400e+04, float %43, float %41) #4
  %45 = tail call float @air.floor.f32(float %44) #4
  %46 = tail call float @air.fabs.f32(float %45) #4
  %47 = tail call float @air.sqrt.f32(float %46) #4
  %48 = ashr i32 %37, 31
  %49 = mul i32 %8, 3
  %50 = zext i32 %49 to i64
  %51 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %50
  store i32 %24, i32 addrspace(1)* %51, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %52 = add i32 %49, 1
  %53 = zext i32 %52 to i64
  %54 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %53
  store i32 0, i32 addrspace(1)* %54, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %55 = add i32 %49, 2
  %56 = zext i32 %55 to i64
  %57 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %56
  store i32 %36, i32 addrspace(1)* %57, align 4, !tbaa !31, !alias.scope !48, !noalias !49
  %58 = shl i32 %8, 1
  %59 = zext i32 %58 to i64
  %60 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %59
  store i32 %37, i32 addrspace(1)* %60, align 4, !tbaa !31, !alias.scope !50, !noalias !51
  %61 = or i32 %58, 1
  %62 = zext i32 %61 to i64
  %63 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %62
  store i32 %48, i32 addrspace(1)* %63, align 4, !tbaa !31, !alias.scope !50, !noalias !51
  %64 = getelementptr inbounds float, float addrspace(1)* %6, i64 %13
  store float %47, float addrspace(1)* %64, align 4, !tbaa !52, !alias.scope !54, !noalias !55
  %65 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %17, half addrspace(1)* %65, align 2, !tbaa !44, !alias.scope !56, !noalias !57
  ret void
}


declare float @air.convert.f.f32.u.i32(i32) local_unnamed_addr #1


declare i32 @air.min.u.i32(i32, i32) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare float @air.floor.f32(float) local_unnamed_addr #1


declare float @air.fma.f32(float, float, float) local_unnamed_addr #1


declare i32 @air.max.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.sqrt.f32(float) local_unnamed_addr #1


declare float @air.fabs.f32(float) local_unnamed_addr #1

attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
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
!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"iu"}
!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"ii", !"air.arg_unused"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"ff", !"air.arg_unused"}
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
!30 = !{!"src_572b2bda374762ef616b1976.metal"}
!31 = !{!32, !32, i64 0}
!32 = !{!"int", !33, i64 0}
!33 = !{!"omnipotent char", !34, i64 0}
!34 = !{!"Simple C++ TBAA"}
!35 = !{!36}
!36 = distinct !{!36, !37, !"air-alias-scope-arg(0)"}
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
