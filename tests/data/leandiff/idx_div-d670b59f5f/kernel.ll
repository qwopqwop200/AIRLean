
source_filename = "src_78a8000dc1b0bd4e67724d89.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { i32 }

@_ZZ9uninit_tgPU9MTLdeviceijE1t = internal unnamed_addr addrspace(3) global [64 x i32] undef, align 4
@_ZZ16tg_oob_neighbourPU9MTLdeviceiPU9MTLdeviceKijE1a = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4
@_ZZ16tg_oob_neighbourPU9MTLdeviceiPU9MTLdeviceKijE1b = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4
@_ZZ12early_returnPU9MTLdeviceiRU11MTLconstantKjjjE1s = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4































































declare i32 @air.convert.s.i32.f.f32(float) local_unnamed_addr #2
















define void @idx_div(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #1 {
  %5 = zext i32 %3 to i64
  %6 = getelementptr inbounds float, float addrspace(1)* %0, i64 %5
  %7 = load float, float addrspace(1)* %6, align 4, !tbaa !67, !alias.scope !79, !noalias !82
  %8 = load float, float addrspace(1)* %2, align 4, !tbaa !67, !alias.scope !85, !noalias !86
  %9 = fdiv fast float %7, %8
  %10 = tail call i32 @air.convert.s.i32.f.f32(float %9) #7
  %11 = sext i32 %10 to i64
  %12 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %11
  store i32 1, i32 addrspace(1)* %12, align 4, !tbaa !55, !alias.scope !87, !noalias !88
  ret void
}










































































































attributes #1 = { argmemonly mustprogress nofree nosync nounwind willreturn "approx-func-fp-math"="true" "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-infs-fp-math"="true" "no-nans-fp-math"="true" "no-signed-zeros-fp-math"="true" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "unsafe-fp-math"="true" }
attributes #2 = { mustprogress nofree nosync nounwind readnone willreturn }




attributes #7 = { nounwind readnone willreturn }


!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!24}
!air.compile_options = !{!48, !49, !50}
!llvm.ident = !{!51}
!air.version = !{!52}
!air.language_version = !{!53}
!air.source_file_name = !{!54}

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









!20 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"x"}
!21 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}


!24 = !{void (float addrspace(1)*, i32 addrspace(1)*, float addrspace(1)*, i32)* @idx_div, !10, !25}
!25 = !{!20, !21, !26, !27}
!26 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"y"}
!27 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"l"}




















!48 = !{!"air.compile.denorms_disable"}
!49 = !{!"air.compile.fast_math_enable"}
!50 = !{!"air.compile.framebuffer_fetch_enable"}
!51 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!52 = !{i32 2, i32 9, i32 0}
!53 = !{!"Metal", i32 3, i32 2, i32 0}
!54 = !{!"src_78a8000dc1b0bd4e67724d89.metal"}
!55 = !{!56, !56, i64 0}
!56 = !{!"int", !57, i64 0}
!57 = !{!"omnipotent char", !58, i64 0}
!58 = !{!"Simple C++ TBAA"}








!67 = !{!68, !68, i64 0}
!68 = !{!"float", !57, i64 0}










!79 = !{!80}
!80 = distinct !{!80, !81, !"air-alias-scope-arg(0)"}
!81 = distinct !{!81, !"air-alias-scopes(idx_div)"}
!82 = !{!83, !84}
!83 = distinct !{!83, !81, !"air-alias-scope-arg(1)"}
!84 = distinct !{!84, !81, !"air-alias-scope-arg(2)"}
!85 = !{!84}
!86 = !{!80, !83}
!87 = !{!83}
!88 = !{!80, !84}








































