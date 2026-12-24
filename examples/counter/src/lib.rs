#![no_std]
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU32, Ordering};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

/// 스핀 락으로 지키는 값
pub struct Lock<T> { held: AtomicU32, value: UnsafeCell<T> }
unsafe impl<T: Send> Sync for Lock<T> {}

impl<T> Lock<T> {
    const fn new(value: T) -> Self { Lock { held: AtomicU32::new(0), value: UnsafeCell::new(value) } }
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        while self.held.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed).is_err() {
            core::hint::spin_loop();
        }
        let r = f(unsafe { &mut *self.value.get() });
        self.held.store(0, Ordering::Release);
        r
    }
}

static COUNT: Lock<u32> = Lock::new(0);

/// 하나 늘리고 늘어난 값을 돌려준다
#[no_mangle] pub extern "C" fn incr() -> u32 { COUNT.with(|n| { *n = n.wrapping_add(1); *n }) }
#[no_mangle] pub extern "C" fn get() -> u32 { COUNT.with(|n| *n) }
