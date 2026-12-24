//! Canonical ABI의 껍데기: `realloc`, 문자열 인자와 결과
use crate::alloc::Heap;
use std_alloc::{string::String, vec::Vec};

/// 문자열 결과가 놓이는 자리 (주소, 길이)
#[repr(C)]
pub struct Ret { ptr: *mut u8, len: usize }
static mut RET: Ret = Ret { ptr: core::ptr::null_mut(), len: 0 };

/// Canonical ABI가 쓰는 정렬은 8 이하이다
#[no_mangle]
unsafe extern "C" fn cabi_realloc(old: *mut u8, old_len: usize, align: usize, new_len: usize) -> *mut u8 {
    if new_len == 0 { return align as *mut u8; }
    let p = Heap::take(new_len);
    if p.is_null() { core::arch::wasm32::unreachable() }
    if old_len != 0 {
        core::ptr::copy_nonoverlapping(old, p, old_len.min(new_len));
        Heap::give(old, old_len);
    }
    p
}

/// 인자로 받은 문자열은 이제 우리 것이다
#[inline(always)]
pub unsafe fn arg_string(p: *mut u8, n: usize) -> String { String::from_utf8_unchecked(Vec::from_raw_parts(p, n, n)) }

/// 결과 문자열은 `post`까지 살아 있다
#[inline(always)]
pub unsafe fn ret_string(s: String) -> *const Ret {
    let mut b = s.into_bytes().into_boxed_slice();
    RET = Ret { ptr: b.as_mut_ptr(), len: b.len() };
    core::mem::forget(b);
    &raw const RET
}

#[inline(always)]
pub unsafe fn post_string(r: *const Ret) {
    let r = &*r;
    drop(Vec::from_raw_parts(r.ptr, r.len, r.len));
}
