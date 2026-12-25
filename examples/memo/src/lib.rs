// 스레드마다 인스턴스를 따로 만드는 모듈. 메모리는 import하고 모두가 함께 쓴다.
// 전역 변수(last_n, last_r)는 인스턴스의 것이라, 자기 인스턴스를 부르는 스레드가 잠그지 않고 쓴다.
#![no_std]
#![feature(asm_experimental_arch)]
use core::arch::{asm, global_asm};
use core::sync::atomic::{AtomicU32, Ordering};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

global_asm!(".globaltype last_n, i32", ".globaltype last_r, i32", "last_n:", "last_r:");

/// 지금까지 모든 스레드가 부른 `tick`의 수
static TICKS: AtomicU32 = AtomicU32::new(0);

#[no_mangle]
pub extern "C" fn tick() -> u32 {
    TICKS.fetch_add(1, Ordering::Relaxed).wrapping_add(1)
}

/// n의 세제곱. 마지막 답을 이 인스턴스의 전역 변수에 기억해 둔다.
#[no_mangle]
pub extern "C" fn cube(n: u32) -> u32 {
    let (m, r): (u32, u32);
    unsafe { asm!("global.get last_n", "local.set {0}", "global.get last_r", "local.set {1}", out(local) m, out(local) r) };
    if m == n {
        return r;
    }
    let r = n.wrapping_mul(n).wrapping_mul(n);
    unsafe { asm!("local.get {0}", "global.set last_n", "local.get {1}", "global.set last_r", in(local) n, in(local) r) };
    r
}
