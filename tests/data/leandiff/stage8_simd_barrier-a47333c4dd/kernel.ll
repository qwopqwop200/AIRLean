target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"
target triple = "air64-apple-macosx14.0.0"

declare void @air.simdgroup.barrier(i32, i32)

define void @stage8_simd_barrier(i32 addrspace(1)* %out, i32 addrspace(3)* %tg, i32 %lid) {
entry:
  %p = getelementptr inbounds i32, i32 addrspace(3)* %tg, i32 %lid
  store i32 %lid, i32 addrspace(3)* %p, align 4
  call void @air.simdgroup.barrier(i32 2, i32 1)
  %peer = xor i32 %lid, 1
  %q = getelementptr inbounds i32, i32 addrspace(3)* %tg, i32 %peer
  %v = load i32, i32 addrspace(3)* %q, align 4
  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %lid
  store i32 %v, i32 addrspace(1)* %o, align 4
  ret void
}

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*, i32 addrspace(3)*, i32)* @stage8_simd_barrier, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3}
!5 = !{i32 2, !"air.thread_position_in_threadgroup"}
