
source_filename = "taint_memory.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ7imp_memPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE3idx = internal unnamed_addr addrspace(3) global i32 undef, align 4
@_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1 = internal unnamed_addr addrspace(3) global i32 undef, align 4















































































































































define void @imp_other_alloc(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3, i32 addrspace(1)* noundef "air-buffer-no-alias" %4) local_unnamed_addr #2 {
  %6 = load i32, i32 addrspace(1)* %0, align 4, !tbaa !47, !alias.scope !127, !noalias !130
  %7 = and i32 %6, 7
  %8 = zext i32 %7 to i64
  %9 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %8
  store volatile i32 0, i32 addrspace(1)* %9, align 4, !tbaa !47, !alias.scope !135, !noalias !136
  %10 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !47, !alias.scope !137, !noalias !138
  %11 = zext i32 %10 to i64
  %12 = getelementptr inbounds float, float addrspace(1)* %1, i64 %11
  %13 = load float, float addrspace(1)* %12, align 4, !tbaa !58, !alias.scope !139, !noalias !140
  %14 = load volatile i32, i32 addrspace(1)* %4, align 4, !tbaa !47, !alias.scope !135, !noalias !136
  %15 = tail call float @air.convert.f.f32.u.i32(i32 %14) #9
  %16 = fadd float %13, %15
  store float %16, float addrspace(1)* %2, align 4, !tbaa !58, !alias.scope !141, !noalias !142
  ret void
}


declare float @air.convert.f.f32.u.i32(i32) local_unnamed_addr #3


















































































































attributes #2 = { argmemonly mustprogress nofree nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
attributes #3 = { mustprogress nofree nosync nounwind readnone willreturn }





attributes #9 = { nounwind readnone willreturn }


!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!29}
!air.compile_options = !{!40, !41, !42}
!llvm.ident = !{!43}
!air.version = !{!44}
!air.language_version = !{!45}
!air.source_file_name = !{!46}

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


!13 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"data"}
!14 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!15 = !{i32 3, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n"}



!19 = !{i32 4, !"air.buffer", !"air.location_index", i32 4, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"s"}

!21 = !{!22, !13, !14, !15, !19}
!22 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"gen"}






!29 = !{void (i32 addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*, i32 addrspace(1)*)* @imp_other_alloc, !10, !21}










!40 = !{!"air.compile.denorms_disable"}
!41 = !{!"air.compile.fast_math_disable"}
!42 = !{!"air.compile.framebuffer_fetch_enable"}
!43 = !{!"Apple metal version 32023.922 (metalfe-32023.922.4)"}
!44 = !{i32 2, i32 9, i32 0}
!45 = !{!"Metal", i32 4, i32 1, i32 0}
!46 = !{!"taint_memory.metal"}
!47 = !{!48, !48, i64 0}
!48 = !{!"int", !49, i64 0}
!49 = !{!"omnipotent char", !50, i64 0}
!50 = !{!"Simple C++ TBAA"}







!58 = !{!59, !59, i64 0}
!59 = !{!"float", !49, i64 0}



































































!127 = !{!128}
!128 = distinct !{!128, !129, !"air-alias-scope-arg(0)"}
!129 = distinct !{!129, !"air-alias-scopes(imp_other_alloc)"}
!130 = !{!131, !132, !133, !134}
!131 = distinct !{!131, !129, !"air-alias-scope-arg(1)"}
!132 = distinct !{!132, !129, !"air-alias-scope-arg(2)"}
!133 = distinct !{!133, !129, !"air-alias-scope-arg(3)"}
!134 = distinct !{!134, !129, !"air-alias-scope-arg(4)"}
!135 = !{!134}
!136 = !{!128, !131, !132, !133}
!137 = !{!133}
!138 = !{!128, !131, !132, !134}
!139 = !{!131}
!140 = !{!128, !132, !133, !134}
!141 = !{!132}
!142 = !{!128, !131, !133, !134}






























































