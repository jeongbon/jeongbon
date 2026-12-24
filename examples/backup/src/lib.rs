#![no_std]

#[repr(C)]
struct Iovec {
    ptr: *const u8,
    len: usize,
}

#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    fn clock_time_get(id: u32, precision: u64, time: *mut u64) -> u32;
    fn path_open(dir: u32, dirflags: u32, path: *const u8, len: usize, oflags: u32, base: u64, inheriting: u64, fdflags: u32, fd: *mut u32) -> u32;
    fn fd_read(fd: u32, iovs: *const Iovec, n: usize, read: *mut usize) -> u32;
    fn fd_write(fd: u32, iovs: *const Iovec, n: usize, written: *mut usize) -> u32;
    fn fd_close(fd: u32) -> u32;
    fn proc_exit(code: u32) -> !;
}

fn fail() -> ! {
    unsafe { proc_exit(1) }
}

/// 단조 시계
#[inline(never)]
fn now() -> u64 {
    let mut t = 0;
    if unsafe { clock_time_get(1, 0, &mut t) } != 0 {
        fail();
    }
    t
}

/// 첫 번째로 미리 열린 폴더(3번)에서 연다.
#[inline(never)]
fn open(path: *const u8, len: usize, oflags: u32, rights: u64) -> u32 {
    let mut fd = 0;
    if unsafe { path_open(3, 0, path, len, oflags, rights, 0, 0, &mut fd) } != 0 {
        fail();
    }
    fd
}

/// 버퍼에 한 번 읽는다. 0이면 끝이다.
#[inline(never)]
fn read(fd: u32) -> usize {
    let iov = Iovec { ptr: &raw const BUF as *const u8, len: 1024 };
    let mut n = 0;
    if unsafe { fd_read(fd, &iov, 1, &mut n) } != 0 {
        fail();
    }
    n
}

/// 버퍼의 앞 `n`바이트를 다 쓴다.
#[inline(never)]
fn write_all(fd: u32, mut n: usize) {
    let mut p = &raw const BUF as *const u8;
    while n != 0 {
        let iov = Iovec { ptr: p, len: n };
        let mut k = 0;
        if unsafe { fd_write(fd, &iov, 1, &mut k) } != 0 || k == 0 || k > n {
            fail();
        }
        p = p.wrapping_add(k);
        n -= k;
    }
}

#[inline(never)]
fn close(fd: u32) {
    if unsafe { fd_close(fd) } != 0 {
        fail();
    }
}

static mut BUF: [u8; 1024] = [0; 1024];

/// `note.txt`를 `note.bak`에 베끼고, 걸린 나노초를 돌려준다.
#[no_mangle]
pub extern "C" fn backup() -> u64 {
    let t0 = now();
    let from = open(b"note.txt".as_ptr(), 8, 0, 2);
    let to = open(b"note.bak".as_ptr(), 8, 1 | 8, 64);
    loop {
        let n = read(from);
        if n == 0 {
            break;
        }
        write_all(to, n);
    }
    close(from);
    close(to);
    now().wrapping_sub(t0)
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
