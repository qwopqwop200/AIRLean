target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
  %vp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0
  %vi = load i32, i32 addrspace(1)* %vp, align 4
  %vf = bitcast i32 %vi to float
  %fp = bitcast i32 addrspace(1)* %out to float addrspace(1)*
  %r = call float @air.atomic.global.sub.f32(float addrspace(1)* %fp, float %vf, i32 0, i32 2, i1 true)
  ret void
}
declare float @air.atomic.global.sub.f32(float addrspace(1)*, float, i32, i32, i1)







!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
