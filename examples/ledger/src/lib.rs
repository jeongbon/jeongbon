#![no_std]
#![feature(stdarch_wasm_atomic_wait)]
use core::arch::wasm32::{memory_atomic_notify, memory_atomic_wait32};
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU32, Ordering::{Acquire, Relaxed, Release}};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

/// 기다리는 스레드를 재우는 뮤텍스. Rust 표준 라이브러리의 futex 뮤텍스와 같은 알고리즘이다.
/// 0: 열림, 1: 잠김, 2: 잠겼고 자는 스레드가 있을 수 있음
pub struct Mutex { state: AtomicU32 }

impl Mutex {
    #[inline(never)]
    fn lock(&self) {
        if self.state.compare_exchange(0, 1, Acquire, Relaxed).is_err() { self.lock_contended() }
    }

    #[inline(never)]
    fn lock_contended(&self) {
        let mut state = self.spin();
        if state == 0 {
            match self.state.compare_exchange(0, 1, Acquire, Relaxed) {
                Ok(_) => return,
                Err(s) => state = s,
            }
        }
        loop {
            if state != 2 && self.state.swap(2, Acquire) == 0 { return }
            unsafe { memory_atomic_wait32(self.state.as_ptr() as *mut i32, 2, -1) };
            state = self.spin();
        }
    }

    fn spin(&self) -> u32 {
        let mut spin = 100;
        loop {
            let state = self.state.load(Relaxed);
            if state != 1 || spin == 0 { return state }
            core::hint::spin_loop();
            spin -= 1;
        }
    }

    #[inline(never)]
    fn unlock(&self) {
        if self.state.swap(0, Release) == 2 {
            unsafe { memory_atomic_notify(self.state.as_ptr() as *mut i32, 1) };
        }
    }
}

/// 맞바꾸기로 만든 스핀 락
pub struct Spin { held: AtomicU32 }

impl Spin {
    fn lock(&self) { while self.held.swap(1, Acquire) != 0 { core::hint::spin_loop() } }
    fn unlock(&self) { self.held.store(0, Release) }
}

struct Shared<T>(UnsafeCell<T>);
unsafe impl<T> Sync for Shared<T> {}

static LOCK: Mutex = Mutex { state: AtomicU32::new(0) };
static TOTAL: Shared<u32> = Shared(UnsafeCell::new(0));
static SPIN: Spin = Spin { held: AtomicU32::new(0) };
static CALLS: Shared<u32> = Shared(UnsafeCell::new(0));

/// 부른 횟수를 센다 (바깥에서는 보이지 않는다)
#[inline(never)]
fn note() {
    SPIN.lock();
    unsafe { *CALLS.0.get() = (*CALLS.0.get()).wrapping_add(1) };
    SPIN.unlock();
}

/// 합계에 `n`을 더하고 새 합계를 돌려준다
#[no_mangle]
pub extern "C" fn add(n: u32) -> u32 {
    LOCK.lock();
    note();
    let v = unsafe { let p = TOTAL.0.get(); *p = (*p).wrapping_add(n); *p };
    LOCK.unlock();
    v
}

/// 지금 합계
#[no_mangle]
pub extern "C" fn total() -> u32 {
    LOCK.lock();
    let v = unsafe { *TOTAL.0.get() };
    LOCK.unlock();
    v
}
