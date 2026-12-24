//! 목록을 받아 하나를 고르는 컴포넌트의 코어 모듈:
//! `best: func(items: list<record { name: string, price: u32, qty: u32 }>) -> option<record { … }>`
#![no_std]
extern crate alloc as std_alloc;
mod alloc;
mod abi;

#[global_allocator]
static HEAP: alloc::Heap = alloc::Heap;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

/// 메모리에 놓인 물건 하나
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Item { name: *mut u8, len: usize, price: u32, qty: u32 }

/// 결과 자리: 꼬리표와 물건
#[repr(C)]
pub struct Ret { tag: u32, item: Item }
static mut RET: Ret = Ret { tag: 0, item: Item { name: core::ptr::null_mut(), len: 0, price: 0, qty: 0 } };

/// 값(단가 × 수량)이 가장 큰 물건. 같으면 앞의 것이다. 고르지 않은 이름은 되돌린다.
#[export_name = "best"]
unsafe extern "C" fn best(p: *mut Item, n: usize) -> *const Ret {
    let r = &raw mut RET;
    if n == 0 { (*r).tag = 0; return r; }
    let mut b = *p;
    let mut i = 1;
    while i < n {
        let x = *p.add(i);
        if x.price as u64 * x.qty as u64 > b.price as u64 * b.qty as u64 {
            abi::free(b.name, b.len);
            b = x;
        } else {
            abi::free(x.name, x.len);
        }
        i += 1;
    }
    abi::free(p as *mut u8, n * 16);
    (*r).tag = 1;
    (*r).item = b;
    r
}

/// 돌려준 이름을 치운다
#[export_name = "cabi_post_best"]
unsafe extern "C" fn best_post(r: *const Ret) {
    if (*r).tag != 0 { abi::free((*r).item.name, (*r).item.len) }
}
