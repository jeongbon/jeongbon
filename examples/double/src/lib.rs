#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "[export]$root")]
extern "C" {
    #[link_name = "[stream-read-0]double"]
    fn stream_read(xs: u32, buf: *const AtomicU32, n: u32) -> u32;
    #[link_name = "[stream-drop-readable-0]double"]
    fn stream_drop_readable(xs: u32);
    /// 아래 32비트는 읽는 끝, 위 32비트는 쓰는 끝
    #[link_name = "[stream-new-1]double"]
    fn stream_new() -> u64;
    #[link_name = "[stream-write-1]double"]
    fn stream_write(tx: u32, buf: *const AtomicU32, n: u32) -> u32;
    #[link_name = "[stream-drop-writable-1]double"]
    fn stream_drop_writable(tx: u32);
    #[link_name = "[task-return]double"]
    fn task_return(rx: u32);
}

/// 읽은 값이 놓이고, 두 배가 되어 나가는 자리
const N: usize = 64;
static BUF: [AtomicU32; N] = [const { AtomicU32::new(0) }; N];

const EXIT: u32 = 0;
const DROPPED: u32 = 1;

/// 버퍼의 앞 `n`개를 두 배로 만든다
#[inline(never)]
fn twice(n: u32) {
    for x in BUF.iter().take(n as usize) {
        x.store(x.load(Relaxed).wrapping_mul(2), Relaxed);
    }
}

/// 버퍼의 앞 `n`개를 보낸다. 바깥이 더 읽지 않겠다고 하면 거짓이다
#[inline(always)]
fn send(tx: u32, n: u32) -> bool {
    let mut i = 0;
    while i < n {
        let r = unsafe { stream_write(tx, BUF.as_ptr().wrapping_add(i as usize), n - i) };
        if r & 15 == DROPPED {
            return false;
        }
        i += r >> 4;
    }
    true
}

/// 비동기 export `double(xs)`: 스트림을 바로 돌려주고, 받은 값을 받는 대로 두 배로 흘려 보낸다
#[export_name = "[async-lift]double"]
pub extern "C" fn double(xs: u32) -> u32 {
    let ends = unsafe { stream_new() };
    let tx = (ends >> 32) as u32;
    unsafe { task_return(ends as u32) };
    loop {
        let r = unsafe { stream_read(xs, BUF.as_ptr(), N as u32) };
        let n = r >> 4;
        twice(n);
        if !send(tx, n) || r & 15 == DROPPED {
            break;
        }
    }
    unsafe {
        stream_drop_readable(xs);
        stream_drop_writable(tx);
    }
    EXIT
}

/// 첫 호출이 늘 끝까지 가므로 불리지 않는다
#[export_name = "[callback][async-lift]double"]
pub extern "C" fn double_callback(_event: u32, _index: u32, _code: u32) -> u32 {
    EXIT
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
