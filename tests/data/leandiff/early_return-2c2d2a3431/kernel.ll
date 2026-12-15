
source_filename = "src_bad9e8ec0ddbe35f9f29df06.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::_atomic" = type { i32 }

@_ZZ9uninit_tgPU9MTLdeviceijE1t = internal unnamed_addr addrspace(3) global [64 x i32] undef, align 4
@_ZZ16tg_oob_neighbourPU9MTLdeviceiPU9MTLdeviceKijE1a = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4
@_ZZ16tg_oob_neighbourPU9MTLdeviceiPU9MTLdeviceKijE1b = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4
@_ZZ12early_returnPU9MTLdeviceiRU11MTLconstantKjjjE1s = internal unnamed_addr addrspace(3) global [32 x i32] undef, align 4





















































































































































define void @early_return(i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %0, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %1, i32 noundef %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = load i32, i32 addrspace(2)* %1, align 4, !tbaa !55, !alias.scope !117, !noalias !120
  %6 = icmp ugt i32 %5, %2
  br i1 %6, label %7, label %13

7:                                                ; preds = %4
  %8 = zext i32 %2 to i64
  %9 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %8
  %10 = zext i32 %3 to i64
  %11 = getelementptr inbounds [32 x i32], [32 x i32] addrspace(3)* @_ZZ12early_returnPU9MTLdeviceiRU11MTLconstantKjjjE1s, i64 0, i64 %10
  store i32 1, i32 addrspace(3)* %11, align 4, !tbaa !55
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #6
  %12 = load i32, i32 addrspace(3)* %11, align 4, !tbaa !55
  store i32 %12, i32 addrspace(1)* %9, align 4, !tbaa !55, !alias.scope !120, !noalias !117
  br label %13

13:                                               ; preds = %4, %7
  ret void
}





















declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #4







attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }



attributes #4 = { convergent mustprogress nounwind willreturn }

attributes #6 = { convergent nounwind willreturn }



!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!40}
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

!12 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}









!22 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"l"}

















!40 = !{void (i32 addrspace(1)*, i32 addrspace(2)*, i32, i32)* @early_return, !10, !41}
!41 = !{!12, !42, !22, !43}
!42 = !{i32 1, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}
!43 = !{i32 3, !"air.thread_position_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"t"}




!48 = !{!"air.compile.denorms_disable"}
!49 = !{!"air.compile.fast_math_disable"}
!50 = !{!"air.compile.framebuffer_fetch_enable"}
!51 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!52 = !{i32 2, i32 9, i32 0}
!53 = !{!"Metal", i32 3, i32 2, i32 0}
!54 = !{!"src_bad9e8ec0ddbe35f9f29df06.metal"}
!55 = !{!56, !56, i64 0}
!56 = !{!"int", !57, i64 0}
!57 = !{!"omnipotent char", !58, i64 0}
!58 = !{!"Simple C++ TBAA"}


























































!117 = !{!118}
!118 = distinct !{!118, !119, !"air-alias-scope-arg(1)"}
!119 = distinct !{!119, !"air-alias-scopes(early_return)"}
!120 = !{!121}
!121 = distinct !{!121, !119, !"air-alias-scope-arg(0)"}







