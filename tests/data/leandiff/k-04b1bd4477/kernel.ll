target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-f64:64:64-v16:16:16-v24:32:32-v32:32:32-v48:64:64-v64:64:64-v96:128:128-v128:128:128-v192:256:256-v256:256:256-v512:512:512-v1024:1024:1024-n8:16:32"
target triple = "air64_v29-apple-macosx27.2.0"
define void @k(i32 addrspace(1)* %out, i32 addrspace(1)* %in, i32 %gid) {
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %gid
  %x = load i32, i32 addrspace(1)* %ip, align 4
  %c = icmp ne i32 %x, 12345
  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  %v = load i32, i32 addrspace(3)* %tp, align 4
  %i = add i32 %v, %gid
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  br i1 %c, label %t, label %e
t:
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %e
e:
  ret void
}
@tg = internal addrspace(3) global [64 x i32] undef, align 4







!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
