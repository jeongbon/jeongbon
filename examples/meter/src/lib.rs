#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "clock")]
extern "C" {
    fn now() -> u32;
}

/// 지난번 `tick` 때의 시각
static LAST: AtomicU32 = AtomicU32::new(0);

/// 지난번 `tick`에서 지금까지 흐른 시간 (처음에는 0에서부터)
#[no_mangle]
pub extern "C" fn tick() -> u32 {
    let t = unsafe { now() };
    let d = t.wrapping_sub(LAST.load(Relaxed));
    LAST.store(t, Relaxed);
    d
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
