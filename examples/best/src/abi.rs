//! Canonical ABI의 껍데기: `realloc`과 받은 자리의 되돌리기
use crate::alloc::Heap;

/// 자리를 얻거나 옮긴다. Canonical ABI가 쓰는 정렬은 8 이하이고, 크기 0의 자리는 정렬만 맞는 주소이다.
#[no_mangle]
unsafe extern "C" fn cabi_realloc(old: *mut u8, old_len: usize, align: usize, new_len: usize) -> *mut u8 {
    let mut p = align as *mut u8;
    if new_len != 0 {
        p = Heap::take(new_len);
        if p.is_null() { core::arch::wasm32::unreachable() }
    }
    if old_len != 0 {
        core::ptr::copy(old, p, old_len.min(new_len));
        Heap::give(old, old_len);
    }
    p
}

/// 받은 자리를 되돌린다 (크기 0이면 자리가 없다)
#[inline(always)]
pub unsafe fn free(p: *mut u8, n: usize) { if n != 0 { Heap::give(p, n) } }
