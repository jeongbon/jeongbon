#![no_std]

#[repr(C)]
struct Iovec {
    ptr: *const u8,
    len: usize,
}

#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    fn fd_write(fd: u32, iovs: *const Iovec, n: usize, written: *mut usize) -> u32;
}

/// `buf`를 표준 출력에 다 쓴다. 바깥이 일부만 쓰면 나머지를 다시 쓰고, 실패하면 멈춘다.
fn write_all(mut buf: &[u8]) {
    while !buf.is_empty() {
        let iov = Iovec { ptr: buf.as_ptr(), len: buf.len() };
        let mut n = 0;
        if unsafe { fd_write(1, &iov, 1, &mut n) } != 0 {
            return;
        }
        match buf.get(n..) {
            Some(rest) if n != 0 => buf = rest,
            _ => return,
        }
    }
}

#[no_mangle]
pub extern "C" fn _start() {
    write_all(b"Hello, world!\n");
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
