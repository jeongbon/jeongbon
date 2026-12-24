#![no_std]

#[no_mangle]
pub extern "C" fn mul(a: u64, b: u64) -> u64 {
    a.wrapping_mul(b)
}

#[no_mangle]
pub extern "C" fn addf(a: f64, b: f64) -> f64 {
    a + b
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
