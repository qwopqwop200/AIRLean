
source_filename = "taint_memory.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ7imp_memPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE3idx = internal unnamed_addr addrspace(3) global i32 undef, align 4
@_ZZ14imp_collateralPU9MTLdeviceKfS0_PU9MTLdevicefRU11MTLconstantKjjE2tg.1 = internal unnamed_addr addrspace(3) global i32 undef, align 4

































































































































































































































define void @imp_loop(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 addrspace(2)* nocapture noundef readonly align 4 dereferenceable(4) "air-buffer-no-alias" %3) local_unnamed_addr #6 {
  %5 = load i32, i32 addrspace(1)* %0, align 4, !tbaa !47, !alias.scope !175, !noalias !178
  %6 = icmp eq i32 %5, 0
  br i1 %6, label %7, label %14

7:                                                ; preds = %14, %4
  %8 = phi float [ 0.000000e+00, %4 ], [ %21, %14 ]
  %9 = load i32, i32 addrspace(2)* %3, align 4, !tbaa !47, !alias.scope !182, !noalias !183
  %10 = zext i32 %9 to i64
  %11 = getelementptr inbounds float, float addrspace(1)* %1, i64 %10
  %12 = load float, float addrspace(1)* %11, align 4, !tbaa !58, !alias.scope !184, !noalias !185
  %13 = fadd float %8, %12
  store float %13, float addrspace(1)* %2, align 4, !tbaa !58, !alias.scope !186, !noalias !187
  ret void

14:                                               ; preds = %4, %14
  %15 = phi i32 [ %22, %14 ], [ 0, %4 ]
  %16 = phi float [ %21, %14 ], [ 0.000000e+00, %4 ]
  %17 = and i32 %15, 15
  %18 = zext i32 %17 to i64
  %19 = getelementptr inbounds float, float addrspace(1)* %1, i64 %18
  %20 = load float, float addrspace(1)* %19, align 4, !tbaa !58, !alias.scope !184, !noalias !185
  %21 = fadd float %16, %20
  %22 = add nuw i32 %15, 1
  %23 = icmp eq i32 %22, %5
  br i1 %23, label %7, label %14, !llvm.loop !188
}




























attributes #6 = { argmemonly mustprogress nofree norecurse nosync nounwind "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }





!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!35}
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



















!35 = !{void (i32 addrspace(1)*, float addrspace(1)*, float addrspace(1)*, i32 addrspace(2)*)* @imp_loop, !10, !36}
!36 = !{!37, !13, !14, !15}
!37 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"gen"}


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







































!99 = !{!"llvm.loop.mustprogress"}











































































!175 = !{!176}
!176 = distinct !{!176, !177, !"air-alias-scope-arg(0)"}
!177 = distinct !{!177, !"air-alias-scopes(imp_loop)"}
!178 = !{!179, !180, !181}
!179 = distinct !{!179, !177, !"air-alias-scope-arg(1)"}
!180 = distinct !{!180, !177, !"air-alias-scope-arg(2)"}
!181 = distinct !{!181, !177, !"air-alias-scope-arg(3)"}
!182 = !{!181}
!183 = !{!176, !179, !180}
!184 = !{!179}
!185 = !{!176, !180, !181}
!186 = !{!180}
!187 = !{!176, !179, !181}
!188 = distinct !{!188, !99}
















