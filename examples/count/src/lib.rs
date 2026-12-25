#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "[export]$root")]
extern "C" {
    /// 아래 32비트는 읽는 끝, 위 32비트는 쓰는 끝
    #[link_name = "[stream-new-0]count"]
    fn stream_new() -> u64;
    #[link_name = "[stream-write-0]count"]
    fn stream_write(tx: u32, buf: *const AtomicU32, n: u32) -> u32;
    #[link_name = "[stream-drop-writable-0]count"]
    fn stream_drop(tx: u32);
    #[link_name = "[task-return]count"]
    fn task_return(rx: u32);
}

/// 스트림에 쓸 값이 놓이는 자리
const N: usize = 64;
static BUF: [AtomicU32; N] = [const { AtomicU32::new(0) }; N];

const EXIT: u32 = 0;
const DROPPED: u32 = 1;

/// 버퍼의 앞 `n`개를 `i`, `i + 1`, …로 채운다
#[inline(never)]
fn fill(n: u32, i: u32) {
    let mut v = i;
    for x in BUF.iter().take(n as usize) {
        x.store(v, Relaxed);
        v = v.wrapping_add(1);
    }
}

/// 비동기 export `count(n)`: 스트림을 바로 돌려주고, 0부터 `n - 1`까지 흘려 보낸다
#[export_name = "[async-lift]count"]
pub extern "C" fn count(n: u32) -> u32 {
    let ends = unsafe { stream_new() };
    let tx = (ends >> 32) as u32;
    unsafe { task_return(ends as u32) };
    let mut i = 0;
    while i < n {
        let k = (n - i).min(N as u32);
        fill(k, i);
        let r = unsafe { stream_write(tx, BUF.as_ptr(), k) };
        i += r >> 4;
        // 바깥이 더 읽지 않겠다고 한다
        if r & 15 == DROPPED {
            break;
        }
    }
    unsafe { stream_drop(tx) };
    EXIT
}

/// 첫 호출이 늘 끝까지 가므로 불리지 않는다
#[export_name = "[callback][async-lift]count"]
pub extern "C" fn count_callback(_event: u32, _index: u32, _code: u32) -> u32 {
    EXIT
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
