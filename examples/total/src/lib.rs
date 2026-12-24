#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "[export]$root")]
extern "C" {
    #[link_name = "[stream-read-0]total"]
    fn stream_read(xs: u32, buf: *const AtomicU32, n: u32) -> u32;
    #[link_name = "[stream-drop-readable-0]total"]
    fn stream_drop(xs: u32);
    #[link_name = "[task-return]total"]
    fn task_return(x: u32);
}

/// 스트림에서 읽은 값이 놓이는 자리
const N: usize = 64;
static BUF: [AtomicU32; N] = [const { AtomicU32::new(0) }; N];

const EXIT: u32 = 0;
const DROPPED: u32 = 1;

/// 버퍼의 앞 `n`개를 `s`에 더한다
#[inline(never)]
fn add(n: u32, s: u32) -> u32 {
    let mut s = s;
    for x in BUF.iter().take(n as usize) {
        s = s.wrapping_add(x.load(Relaxed));
    }
    s
}

/// 비동기 export `total(xs)`: 스트림이 닫힐 때까지 읽어 모두 더한다
#[export_name = "[async-lift]total"]
pub extern "C" fn total(xs: u32) -> u32 {
    let mut s = 0;
    loop {
        let r = unsafe { stream_read(xs, BUF.as_ptr(), N as u32) };
        s = add(r >> 4, s);
        if r & 15 == DROPPED {
            break;
        }
    }
    unsafe {
        stream_drop(xs);
        task_return(s);
    }
    EXIT
}

/// 첫 호출이 늘 끝까지 가므로 불리지 않는다
#[export_name = "[callback][async-lift]total"]
pub extern "C" fn total_callback(_event: u32, _index: u32, _code: u32) -> u32 {
    EXIT
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
