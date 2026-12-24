//! 작은 수학 라이브러리. 증명된 채로 해시로 나눠 준다 (docs/design.md 8.14).
#![no_std]
extern crate alloc as std_alloc;
mod alloc;
use std_alloc::boxed::Box;

#[global_allocator]
static HEAP: alloc::Heap = alloc::Heap;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

/// 최대공약수
#[no_mangle]
#[inline(never)]
pub extern "C" fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// 최소공배수 (2^32로 나눈 나머지)
#[no_mangle]
#[inline(never)]
pub extern "C" fn lcm(a: u32, b: u32) -> u32 {
    a.checked_div(gcd(a, b)).unwrap_or(0).wrapping_mul(b)
}

/// 두 수의 합과 그 절반이 놓일 자리
#[inline(never)]
pub fn new_sum(a: u32, b: u32) -> Box<[u64; 2]> { Box::new([a as u64 + b as u64, 0]) }

/// 합의 절반을 따로 놓는다
#[inline(never)]
pub fn new_half(p: &[u64; 2]) -> Box<u64> { Box::new(p[0] / 2) }

/// 두 수의 평균 (버림): 힙을 거쳐 셈하고 빌린 것은 모두 돌려준다
#[no_mangle]
#[inline(never)]
pub extern "C" fn mean(a: u32, b: u32) -> u32 { *new_half(&new_sum(a, b)) as u32 }
