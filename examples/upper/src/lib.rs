#![no_std]

#[repr(C)]
struct Iovec {
    ptr: *const u8,
    len: usize,
}

#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    fn fd_read(fd: u32, iovs: *const Iovec, n: usize, read: *mut usize) -> u32;
    fn fd_write(fd: u32, iovs: *const Iovec, n: usize, written: *mut usize) -> u32;
    fn proc_exit(code: u32) -> !;
}

fn fail() -> ! {
    unsafe { proc_exit(1) }
}

/// 표준 입력을 한 번 읽는다. 0이면 끝이다.
#[inline(never)]
fn read(buf: &mut [u8; 1024]) -> usize {
    let iov = Iovec { ptr: buf.as_ptr(), len: 1024 };
    let mut n = 0;
    if unsafe { fd_read(0, &iov, 1, &mut n) } != 0 {
        fail();
    }
    n
}

/// `n`바이트를 표준 출력에 다 쓴다.
#[inline(never)]
fn write_all(mut p: *const u8, mut n: usize) {
    while n != 0 {
        let iov = Iovec { ptr: p, len: n };
        let mut k = 0;
        if unsafe { fd_write(1, &iov, 1, &mut k) } != 0 || k == 0 || k > n {
            fail();
        }
        p = p.wrapping_add(k);
        n -= k;
    }
}

/// 영어 소문자를 대문자로 바꾼다.
#[inline(never)]
fn upper(p: *mut u8, n: usize) {
    let mut i = 0;
    while i < n {
        let q = p.wrapping_add(i);
        unsafe { *q = (*q).to_ascii_uppercase() };
        i += 1;
    }
}

static mut BUF: [u8; 1024] = [0; 1024];

#[no_mangle]
pub extern "C" fn _start() {
    let buf = unsafe { &mut *core::ptr::addr_of_mut!(BUF) };
    loop {
        let n = read(buf);
        if n == 0 {
            return;
        }
        upper(buf.as_mut_ptr(), n);
        write_all(buf.as_ptr(), n);
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
