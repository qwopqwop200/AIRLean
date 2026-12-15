
source_filename = "sem_simd_extra.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

%"struct.metal::simdgroup_matrix" = type { <64 x float> }

@_ZZ19prefix_excl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjS4_jE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@_ZZ19prefix_incl_garbagePU9MTLdeviceKfPU9MTLdevicefRU11MTLconstantKjjE2tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4




































declare void @llvm.lifetime.start.p0i8(i64 immarg, i8* nocapture) #1


declare void @llvm.lifetime.end.p0i8(i64 immarg, i8* nocapture) #1







































define void @frexp_f32(float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %1, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %2, i32 noundef %3) local_unnamed_addr #3 {
  %5 = alloca i32, align 4
  %6 = bitcast i32* %5 to i8*
  call void @llvm.lifetime.start.p0i8(i64 4, i8* nonnull %6) #12
  %7 = zext i32 %3 to i64
  %8 = getelementptr inbounds float, float addrspace(1)* %0, i64 %7
  %9 = load float, float addrspace(1)* %8, align 4, !tbaa !60, !alias.scope !88, !noalias !91
  %10 = call float @air.frexp.f32(float %9, i32* nocapture nonnull writeonly %5) #13
  %11 = getelementptr inbounds float, float addrspace(1)* %1, i64 %7
  store float %10, float addrspace(1)* %11, align 4, !tbaa !60, !alias.scope !94, !noalias !95
  %12 = load i32, i32* %5, align 4, !tbaa !49
  %13 = getelementptr inbounds i32, i32 addrspace(1)* %2, i64 %7
  store i32 %12, i32 addrspace(1)* %13, align 4, !tbaa !49, !alias.scope !96, !noalias !97
  call void @llvm.lifetime.end.p0i8(i64 4, i8* nonnull %6) #12
  ret void
}


























































declare float @air.frexp.f32(float, i32* nocapture writeonly) local_unnamed_addr #7























attributes #1 = { argmemonly mustprogress nocallback nofree nosync nounwind willreturn }

attributes #3 = { argmemonly mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }



attributes #7 = { argmemonly mustprogress nounwind willreturn }




attributes #12 = { nounwind }
attributes #13 = { argmemonly nounwind willreturn }



!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6, !7, !8}
!air.kernel = !{!26}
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














!25 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"i"}
!26 = !{void (float addrspace(1)*, float addrspace(1)*, i32 addrspace(1)*, i32)* @frexp_f32, !10, !27}
!27 = !{!28, !29, !30, !25}
!28 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"x"}
!29 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"m"}
!30 = !{i32 2, !"air.buffer", !"air.location_index", i32 2, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"e"}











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







!60 = !{!61, !61, i64 0}
!61 = !{!"float", !51, i64 0}


























!88 = !{!89}
!89 = distinct !{!89, !90, !"air-alias-scope-arg(0)"}
!90 = distinct !{!90, !"air-alias-scopes(frexp_f32)"}
!91 = !{!92, !93}
!92 = distinct !{!92, !90, !"air-alias-scope-arg(1)"}
!93 = distinct !{!93, !90, !"air-alias-scope-arg(2)"}
!94 = !{!92}
!95 = !{!89, !93}
!96 = !{!93}
!97 = !{!89, !92}















