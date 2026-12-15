target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %z = and i32 %x, 0
  %g = zext i32 %gid to i64
  %ov = add nsw i64 %g, 9223372036854775807
  %slot = alloca i64, align 8
  store i64 %ov, i64* %slot, align 8
  %lo = bitcast i64* %slot to i32*
  %v = add i32 %z, 200
  store i32 %v, i32* %lo, align 8
  %r = load i64, i64* %slot, align 8
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %r
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void
}







!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
