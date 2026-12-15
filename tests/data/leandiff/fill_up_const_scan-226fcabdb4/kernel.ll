
source_filename = "sem_simd_extra.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::simdgroup_matrix" = type { <64 x float> }

@_ZZ19prefix_excl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjS4_jE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4

































































































define void @fill_up_const_scan(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 noundef %2) local_unnamed_addr #4 {
  %4 = zext i32 %2 to i64
  %5 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %4
  %6 = load i32, i32 addrspace(1)* %5, align 4, !tbaa !49, !alias.scope !98, !noalias !101
  %7 = tail call i16 @air.get_simdgroup_size.i16() #14
  br label %10

8:                                                ; preds = %10
  %9 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %4
  store i32 %15, i32 addrspace(1)* %9, align 4, !tbaa !49, !alias.scope !101, !noalias !98
  ret void

10:                                               ; preds = %3, %10
  %11 = phi i16 [ 1, %3 ], [ %16, %10 ]
  %12 = phi i32 [ %6, %3 ], [ %15, %10 ]
  %13 = freeze i32 %12
  %14 = tail call i32 @air.simd_shuffle_and_fill_up.u.i32(i32 %13, i32 0, i16 %11, i16 %7) #11
  %15 = add i32 %13, %14
  %16 = shl nuw nsw i16 %11, 1
  %17 = icmp ult i16 %11, 16
  br i1 %17, label %10, label %8, !llvm.loop !103
}











































declare i16 @air.get_simdgroup_size.i16() local_unnamed_addr #8


declare i32 @air.simd_shuffle_and_fill_up.u.i32(i32, i32, i16, i16) local_unnamed_addr #6














attributes #4 = { convergent mustprogress nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }

attributes #6 = { convergent mustprogress nounwind willreturn }

attributes #8 = { mustprogress nofree nosync nounwind readnone willreturn }


attributes #11 = { convergent nounwind willreturn }


attributes #14 = { nounwind readnone willreturn }


!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!31}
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




















!31 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @fill_up_const_scan, !10, !32}
!32 = !{!33, !34, !35}
!33 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"in"}
!34 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"out"}
!35 = !{i32 2, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lid"}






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













































!98 = !{!99}
!99 = distinct !{!99, !100, !"air-alias-scope-arg(0)"}
!100 = distinct !{!100, !"air-alias-scopes(fill_up_const_scan)"}
!101 = !{!102}
!102 = distinct !{!102, !100, !"air-alias-scope-arg(1)"}
!103 = distinct !{!103, !104}
!104 = !{!"llvm.loop.mustprogress"}








