#![no_std]
extern crate alloc as std_alloc;
mod alloc;
use std_alloc::vec::Vec;

#[global_allocator]
static HEAP: alloc::Heap = alloc::Heap;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

pub struct Item { pub price: u32, pub qty: u32 }

pub struct Cart { items: Vec<Item> }

impl Cart {
    pub fn add(&mut self, price: u32, qty: u32) { self.items.push(Item { price, qty }) }
    /// 총액: 모든 품목의 (가격 × 수량)의 합
    pub fn total(&self) -> u64 {
        self.items.iter().map(|i| i.price as u64 * i.qty as u64).fold(0, u64::wrapping_add)
    }
}

/// 슬라이스 합
#[inline(never)]
fn sum(xs: &[u32]) -> u32 { xs.iter().fold(0, |a, b| a.wrapping_add(*b)) }

/// 삽입 정렬
fn insertion_sort(v: &mut [u32]) {
    for i in 1..v.len() {
        let x = v[i];
        let mut j = i;
        while j > 0 && v[j - 1] > x {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
    }
}

static mut CART: Cart = Cart { items: Vec::new() };
static mut NUMS: Vec<u32> = Vec::new();
static TEXT: &str = "proofs are programs and programs are proofs";

#[no_mangle] pub extern "C" fn add(price: u32, qty: u32) { unsafe { (*&raw mut CART).add(price, qty) } }
#[no_mangle] pub extern "C" fn total() -> u64 { unsafe { (*&raw const CART).total() } }
#[no_mangle] pub extern "C" fn clear() { unsafe { (*&raw mut CART).items = Vec::new() } }

/// 0, 1, …, n-1을 담은 Vec을 만들고 합한다
#[no_mangle] pub extern "C" fn build_sum(n: u32) -> u32 {
    let mut v = Vec::new();
    for i in 0..n { v.push(i); }
    sum(&v)
}

#[no_mangle] pub extern "C" fn push(x: u32) { unsafe { (*&raw mut NUMS).push(x) } }
#[no_mangle] pub extern "C" fn sort() { unsafe { insertion_sort(&mut *&raw mut NUMS) } }
#[no_mangle] pub extern "C" fn get(i: u32) -> u32 { unsafe { (&*&raw const NUMS).get(i as usize).copied().unwrap_or(0) } }

/// 문자열에서 바이트 b의 개수
#[no_mangle] pub extern "C" fn count_byte(b: u32) -> u32 {
    TEXT.bytes().fold(0, |n, c| n + (c as u32 == b) as u32)
}
