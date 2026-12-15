
source_filename = "sem_extent.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { float }

@_ZZ9prod64_tgPU9MTLdeviceKiPU9MTLdevicelRU11MTLconstantKjjE4data = internal unnamed_addr addrspace(3) global [32 x i64] undef, align 8

















































































































































































define void @scatter_reversed(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, %"struct.metal::_atomic" addrspace(1)* nocapture noundef "air-buffer-no-alias" %1, i32 noundef %2) local_unnamed_addr #3 {
  %4 = sub nsw i32 0, %2
  %5 = sext i32 %4 to i64
  %6 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %5
  %7 = load i32, i32 addrspace(1)* %6, align 4, !tbaa !50, !alias.scope !111, !noalias !114
  %8 = sext i32 %7 to i64
  %9 = getelementptr inbounds %"struct.metal::_atomic", %"struct.metal::_atomic" addrspace(1)* %1, i64 %8, i32 0
  %10 = tail call float @air.atomic.global.add.f32(float addrspace(1)* nocapture %9, float 1.000000e+00, i32 0, i32 2, i32 0, i1 false) #9
  ret void
}














declare float @air.atomic.global.add.f32(float addrspace(1)* nocapture, float, i32, i32, i32, i1) local_unnamed_addr #6




attributes #3 = { mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }


attributes #6 = { mustprogress nounwind willreturn }


attributes #9 = { nounwind willreturn }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!38}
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



















!30 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"idx"}







!38 = !{void (i32 addrspace(1)*, %"struct.metal::_atomic" addrspace(1)*, i32)* @scatter_reversed, !10, !39}
!39 = !{!30, !40, !42}
!40 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.struct_type_info", !41, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"metal::_atomic", !"air.arg_name", !"out"}
!41 = !{i32 0, i32 4, i32 0, !"float", !"__s"}
!42 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"i"}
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

























































!111 = !{!112}
!112 = distinct !{!112, !113, !"air-alias-scope-arg(0)"}
!113 = distinct !{!113, !"air-alias-scopes(scatter_reversed)"}
!114 = !{!115}
!115 = distinct !{!115, !113, !"air-alias-scope-arg(1)"}
