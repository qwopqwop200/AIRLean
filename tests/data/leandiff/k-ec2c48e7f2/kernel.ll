
source_filename = "src_688cd3fe6c8ae75ddc42d6d4.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"

@_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu = internal unnamed_addr addrspace(3) global [256 x i32] undef, align 4


define void @k(i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %0, i32 addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %1, float addrspace(1)* nocapture noundef readonly "air-buffer-no-alias" %2, half addrspace(1)* nocapture noundef readnone "air-buffer-no-alias" %3, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %4, i32 addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %5, float addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %6, half addrspace(1)* nocapture noundef writeonly "air-buffer-no-alias" %7, i32 noundef %8, i32 noundef %9, i32 noundef %10, i32 noundef %11) local_unnamed_addr #0 {
  %13 = zext i32 %8 to i64
  %14 = getelementptr inbounds i32, i32 addrspace(1)* %0, i64 %13
  %15 = load i32, i32 addrspace(1)* %14, align 4, !tbaa !31, !alias.scope !35, !noalias !38
  %16 = mul i32 %8, -1640531535
  %17 = getelementptr inbounds i32, i32 addrspace(1)* %1, i64 %13
  %18 = load i32, i32 addrspace(1)* %17, align 4, !tbaa !31, !alias.scope !45, !noalias !46
  %19 = getelementptr inbounds float, float addrspace(1)* %2, i64 %13
  %20 = load float, float addrspace(1)* %19, align 4, !tbaa !47, !alias.scope !49, !noalias !50
  %21 = icmp ult i32 %15, 256
  %22 = and i32 %16, 31
  %23 = select i1 %21, i32 %22, i32 31
  %24 = tail call i32 @air.rotate.i32(i32 %16, i32 %23) #3
  %25 = zext i32 %9 to i64
  %26 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %25
  store i32 %24, i32 addrspace(3)* %26, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %27 = add i32 %9, 31
  %28 = urem i32 %27, %10
  %29 = zext i32 %28 to i64
  %30 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %29
  %31 = load i32, i32 addrspace(3)* %30, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %32 = fneg float %20
  %33 = bitcast float %32 to i32
  %34 = and i32 %33, -4096
  %35 = bitcast i32 %34 to float
  %36 = zext i32 %31 to i64
  %37 = shl nuw i64 %36, 32
  %38 = or i64 %37, %36
  %39 = and i32 %31, 2147483646
  %40 = or i32 %39, 1
  %41 = zext i32 %40 to i64
  %42 = sdiv i64 %38, %41
  %43 = trunc i64 %42 to i32
  %44 = tail call i32 @air.mad_hi.u.i32(i32 7, i32 %31, i32 %31) #3
  %45 = and i32 %44, 15
  %46 = tail call i32 @air.extract_bits.u.i32(i32 %43, i32 %45, i32 0) #3
  %47 = icmp eq i32 %46, %16
  br i1 %47, label %48, label %56

48:                                               ; preds = %12
  %49 = fcmp ord float %20, 0.000000e+00
  %50 = tail call float @air.convert.f.f32.u.i1(i1 %49) #3
  %51 = fptrunc float %50 to half
  %52 = tail call i32 @air.add_sat.u.i32(i32 %16, i32 %31) #3
  %53 = trunc i32 %52 to i16
  %54 = tail call half @air.convert.f.f16.s.i16(i16 %53) #3
  %55 = fdiv half %51, %54
  br label %65

56:                                               ; preds = %12
  %57 = tail call i32 @air.hadd.u.i32(i32 %31, i32 -1) #3
  %58 = bitcast i32 %57 to <4 x i8>
  %59 = or i32 %16, 1
  %60 = bitcast i32 %59 to <4 x i8>
  %61 = add <4 x i8> %58, %60
  %62 = bitcast <4 x i8> %61 to <2 x i16>
  %63 = extractelement <2 x i16> %62, i64 0
  %64 = tail call half @air.convert.f.f16.s.i16(i16 %63) #3
  br label %65

65:                                               ; preds = %56, %48
  %66 = phi half [ %55, %48 ], [ %64, %56 ]
  %67 = freeze float %20
  %68 = tail call float @air.simd_shuffle_xor.f32(float %67, i16 12) #4
  %69 = fdiv float %35, %68
  %70 = bitcast float %69 to i32
  %71 = and i32 %70, 2147483647
  %72 = icmp ugt i32 %71, 2139095040
  br i1 %72, label %78, label %73

73:                                               ; preds = %65
  %74 = fcmp oge float %68, %35
  %75 = tail call float @air.convert.f.f32.u.i1(i1 %74) #3
  %76 = tail call float @air.clamp.f32(float %75, float 0xC1E0000000000000, float 0x41DFFFFFE0000000) #3
  %77 = tail call i32 @air.convert.s.i32.f.f32(float %76) #3
  br label %78

78:                                               ; preds = %65, %73
  %79 = phi i32 [ %77, %73 ], [ 0, %65 ]
  %80 = and i32 %15, 255
  %81 = and i32 %9, 254
  %82 = or i32 %81, 1
  %83 = udiv i32 %80, %82
  %84 = tail call i32 @air.ctz.i32(i32 %83, i1 false) #3
  %85 = add i32 %84, %16
  %86 = and i32 %16, 15
  %87 = lshr i32 %31, 7
  %88 = and i32 %87, 15
  %89 = tail call i32 @air.insert_bits.u.i32(i32 %31, i32 255, i32 %86, i32 %88) #3
  %90 = tail call i32 @air.mad24.u.i32(i32 %83, i32 255, i32 %83) #3
  %91 = tail call i32 @air.rhadd.u.i32(i32 %89, i32 %90) #3
  %92 = or i32 %91, %85
  %93 = zext i32 %16 to i64
  %94 = mul nuw i64 %93, %93
  %95 = and i32 %31, 63
  %96 = zext i32 %95 to i64
  %97 = lshr i64 %94, %96
  %98 = trunc i64 %97 to i32
  %99 = tail call i32 @air.popcount.i32(i32 %98) #3
  %100 = and i32 %99, 31
  %101 = ashr i32 %79, %100
  store i32 0, i32 addrspace(3)* %26, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %102 = add i32 %9, 35
  %103 = urem i32 %102, %10
  %104 = zext i32 %103 to i64
  %105 = getelementptr inbounds [256 x i32], [256 x i32] addrspace(3)* @_ZZ1kPU9MTLdeviceKjPU9MTLdeviceKiPU9MTLdeviceKfPU9MTLdeviceKDhPU9MTLdevicejPU9MTLdeviceiPU9MTLdevicefPU9MTLdeviceDhjjjjE3tgu, i64 0, i64 %104
  %106 = load i32, i32 addrspace(3)* %105, align 4, !tbaa !31
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #4
  %107 = tail call half @air.fmin.f16(half %66, half %66) #3
  %108 = fmul half %66, %107
  %109 = mul i32 %8, 3
  %110 = zext i32 %109 to i64
  %111 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %110
  store i32 %106, i32 addrspace(1)* %111, align 4, !tbaa !31, !alias.scope !51, !noalias !52
  %112 = add i32 %109, 1
  %113 = zext i32 %112 to i64
  %114 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %113
  store i32 %92, i32 addrspace(1)* %114, align 4, !tbaa !31, !alias.scope !51, !noalias !52
  %115 = add i32 %109, 2
  %116 = zext i32 %115 to i64
  %117 = getelementptr inbounds i32, i32 addrspace(1)* %4, i64 %116
  store i32 %16, i32 addrspace(1)* %117, align 4, !tbaa !31, !alias.scope !51, !noalias !52
  %118 = shl i32 %8, 1
  %119 = zext i32 %118 to i64
  %120 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %119
  store i32 %18, i32 addrspace(1)* %120, align 4, !tbaa !31, !alias.scope !53, !noalias !54
  %121 = or i32 %118, 1
  %122 = zext i32 %121 to i64
  %123 = getelementptr inbounds i32, i32 addrspace(1)* %5, i64 %122
  store i32 %101, i32 addrspace(1)* %123, align 4, !tbaa !31, !alias.scope !53, !noalias !54
  %124 = getelementptr inbounds float, float addrspace(1)* %6, i64 %119
  store float %68, float addrspace(1)* %124, align 4, !tbaa !47, !alias.scope !55, !noalias !56
  %125 = getelementptr inbounds float, float addrspace(1)* %6, i64 %122
  %126 = bitcast float addrspace(1)* %125 to i32 addrspace(1)*
  store i32 %34, i32 addrspace(1)* %126, align 4, !tbaa !47, !alias.scope !55, !noalias !56
  %127 = getelementptr inbounds half, half addrspace(1)* %7, i64 %13
  store half %108, half addrspace(1)* %127, align 2, !tbaa !57, !alias.scope !59, !noalias !60
  ret void
}


declare half @air.convert.f.f16.s.i16(i16) local_unnamed_addr #1


declare i32 @air.convert.s.i32.f.f32(float) local_unnamed_addr #1


declare i32 @air.mad_hi.u.i32(i32, i32, i32) local_unnamed_addr #1


declare i32 @air.hadd.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.rotate.i32(i32, i32) local_unnamed_addr #1


declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2


declare i32 @air.ctz.i32(i32, i1) local_unnamed_addr #1


declare i32 @air.rhadd.u.i32(i32, i32) local_unnamed_addr #1


declare i32 @air.insert_bits.u.i32(i32, i32, i32, i32) local_unnamed_addr #1


declare i32 @air.mad24.u.i32(i32, i32, i32) local_unnamed_addr #1


declare i32 @air.extract_bits.u.i32(i32, i32, i32) local_unnamed_addr #1


declare float @air.convert.f.f32.u.i1(i1) local_unnamed_addr #1


declare i32 @air.add_sat.u.i32(i32, i32) local_unnamed_addr #1


declare float @air.clamp.f32(float, float, float) local_unnamed_addr #1


declare i32 @air.popcount.i32(i32) local_unnamed_addr #1


declare half @air.fmin.f16(half, half) local_unnamed_addr #1


declare float @air.simd_shuffle_xor.f32(float, i16) local_unnamed_addr #2

attributes #0 = { convergent mustprogress nounwind willreturn "frame-pointer"="all" "min-legal-vector-width"="0" "no-builtins" "no-trapping-math"="true" "stack-protector-buffer-size"="8" }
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
!15 = !{i32 3, !"air.buffer", !"air.location_index", i32 3, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 2, !"air.arg_type_align_size", i32 2, !"air.arg_type_name", !"half", !"air.arg_name", !"hh", !"air.arg_unused"}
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
!30 = !{!"src_688cd3fe6c8ae75ddc42d6d4.metal"}
!31 = !{!32, !32, i64 0}
!32 = !{!"int", !33, i64 0}
!33 = !{!"omnipotent char", !34, i64 0}
!34 = !{!"Simple C++ TBAA"}
!35 = !{!36}
!36 = distinct !{!36, !37, !"air-alias-scope-arg(0)"}
!37 = distinct !{!37, !"air-alias-scopes(k)"}
!38 = !{!39, !40, !41, !42, !43, !44}
!39 = distinct !{!39, !37, !"air-alias-scope-arg(1)"}
!40 = distinct !{!40, !37, !"air-alias-scope-arg(2)"}
!41 = distinct !{!41, !37, !"air-alias-scope-arg(4)"}
!42 = distinct !{!42, !37, !"air-alias-scope-arg(5)"}
!43 = distinct !{!43, !37, !"air-alias-scope-arg(6)"}
!44 = distinct !{!44, !37, !"air-alias-scope-arg(7)"}
!45 = !{!39}
!46 = !{!36, !40, !41, !42, !43, !44}
!47 = !{!48, !48, i64 0}
!48 = !{!"float", !33, i64 0}
!49 = !{!40}
!50 = !{!36, !39, !41, !42, !43, !44}
!51 = !{!41}
!52 = !{!36, !39, !40, !42, !43, !44}
!53 = !{!42}
!54 = !{!36, !39, !40, !41, !43, !44}
!55 = !{!43}
!56 = !{!36, !39, !40, !41, !42, !44}
!57 = !{!58, !58, i64 0}
!58 = !{!"half", !33, i64 0}
!59 = !{!44}
!60 = !{!36, !39, !40, !41, !42, !43}
