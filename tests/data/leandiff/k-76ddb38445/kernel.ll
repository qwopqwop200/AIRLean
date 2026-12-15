target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0
  %i0 = load i32, i32 addrspace(1)* %p0, align 4
  %a0 = bitcast i32 %i0 to float
  %p1 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 1
  %i1 = load i32, i32 addrspace(1)* %p1, align 4
  %a1 = bitcast i32 %i1 to float
  %p2 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 2
  %i2 = load i32, i32 addrspace(1)* %p2, align 4
  %a2 = bitcast i32 %i2 to float
  %p3 = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 3
  %i3 = load i32, i32 addrspace(1)* %p3, align 4
  %a3 = bitcast i32 %i3 to float
  %u = insertelement <2 x float> undef, float %a0, i32 0
  %x = insertelement <2 x float> %u, float %a1, i32 1
  %w = insertelement <2 x float> undef, float %a2, i32 0
  %y = insertelement <2 x float> %w, float %a3, i32 1
  %r = call float @air.dot.v2f32(<2 x float> %x, <2 x float> %y)
  %v = bitcast float %r to i32
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %p, align 4
  ret void
}
declare float @air.dot.v2f32(<2 x float>, <2 x float>)







!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
