#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "$root")]
extern "C" {
    #[link_name = "[waitable-set-new]"]
    fn set_new() -> u32;
    #[link_name = "[waitable-set-drop]"]
    fn set_drop(set: u32);
    #[link_name = "[waitable-join]"]
    fn join(w: u32, set: u32);
    #[link_name = "[context-get-0]"]
    fn context_get() -> u32;
    #[link_name = "[context-set-0]"]
    fn context_set(x: u32);
}
#[link(wasm_import_module = "[export]$root")]
extern "C" {
    /// 아래 32비트는 읽는 끝, 위 32비트는 쓰는 끝
    #[link_name = "[future-new-1]ask"]
    fn future_new() -> u64;
    #[link_name = "[task-return]ask"]
    fn task_return(rx: u32);
    #[link_name = "[async-lower][future-read-0]ask"]
    fn read_start(q: u32, buf: *const AtomicU32) -> u32;
    #[link_name = "[async-lower][future-write-1]ask"]
    fn write_start(tx: u32, buf: *const AtomicU32) -> u32;
    #[link_name = "[future-read-0]ask"]
    fn read_wait(q: u32, buf: *const AtomicU32) -> u32;
    #[link_name = "[future-write-1]ask"]
    fn write_wait(tx: u32, buf: *const AtomicU32) -> u32;
    #[link_name = "[future-drop-readable-0]ask"]
    fn drop_readable(q: u32);
    #[link_name = "[future-drop-writable-1]ask"]
    fn drop_writable(tx: u32);
}

/// 기다리는 호출마다 하나씩 쓰는 자리의 수
const N: usize = 64;
/// 답을 쓸 끝. 0이면 빈 자리이다
static TX: [AtomicU32; N] = [const { AtomicU32::new(0) }; N];
/// 기다리는 `waitable-set`
static SET: [AtomicU32; N] = [const { AtomicU32::new(0) }; N];
/// 받은 값과 답이 놓이는 곳. 마지막 하나는 자리를 얻지 못한 호출이 쓴다
static BUF: [AtomicU32; N + 1] = [const { AtomicU32::new(0) }; N + 1];

const EXIT: u32 = 0;
const WAIT: u32 = 2;
const COMPLETED: u32 = 0;
const BLOCKED: u32 = u32::MAX;
const FUTURE_READ: u32 = 4;

#[inline(always)]
fn at(a: &'static [AtomicU32], k: usize) -> *const AtomicU32 {
    a.as_ptr().wrapping_add(k)
}

/// 빈 자리를 찾아 `tx`를 적는다. 없으면 `N`
#[inline(never)]
fn take(tx: u32) -> usize {
    let mut k = 0;
    while k < N {
        if TX[k].load(Relaxed) == 0 {
            TX[k].store(tx, Relaxed);
            return k;
        }
        k += 1;
    }
    N
}

/// 끝 `w`에 사건이 올 때까지 자리 `k`의 호출을 재운다
#[inline(never)]
fn sleep(k: usize, w: u32) -> u32 {
    unsafe {
        let set = set_new();
        join(w, set);
        (*at(&SET, k)).store(set, Relaxed);
        context_set(k as u32);
        WAIT | set << 4
    }
}

/// 받은 `x`의 답. 받지 못했으면 0
#[inline(always)]
fn solve(code: u32, buf: *const AtomicU32) {
    let buf = unsafe { &*buf };
    let x = buf.load(Relaxed);
    buf.store(if code == COMPLETED { x.wrapping_mul(2).wrapping_add(1) } else { 0 }, Relaxed);
}

/// 답이 건너갔다
#[inline(always)]
fn finish(k: usize) -> u32 {
    let tx = unsafe { &*at(&TX, k) };
    unsafe { drop_writable(tx.load(Relaxed)) };
    tx.store(0, Relaxed);
    EXIT
}

/// `q`를 다 읽었다: 답을 만들어 보낸다
#[inline(never)]
fn answer(k: usize, q: u32, code: u32) -> u32 {
    unsafe { drop_readable(q) };
    let buf = at(&BUF, k);
    solve(code, buf);
    let tx = unsafe { &*at(&TX, k) }.load(Relaxed);
    if unsafe { write_start(tx, buf) } == BLOCKED {
        return sleep(k, tx);
    }
    finish(k)
}

/// 비동기 export `ask(q)`: 퓨처를 바로 돌려주고, `q`에 값 `x`가 오면 `2x + 1`로 답한다.
/// 기다리는 동안은 자므로 여러 호출이 겹친다. 자리가 다 차면 그 자리에서 기다린다.
#[export_name = "[async-lift]ask"]
pub extern "C" fn ask(q: u32) -> u32 {
    let ends = unsafe { future_new() };
    let tx = (ends >> 32) as u32;
    unsafe { task_return(ends as u32) };
    let k = take(tx);
    let buf = at(&BUF, k);
    if k == N {
        unsafe {
            let code = read_wait(q, buf);
            drop_readable(q);
            solve(code, buf);
            write_wait(tx, buf);
            drop_writable(tx);
        }
        return EXIT;
    }
    let code = unsafe { read_start(q, buf) };
    if code == BLOCKED {
        return sleep(k, q);
    }
    answer(k, q, code)
}

/// 기다리던 읽기나 쓰기가 끝났다
#[export_name = "[callback][async-lift]ask"]
pub extern "C" fn ask_callback(event: u32, w: u32, code: u32) -> u32 {
    let k = unsafe { context_get() } as usize;
    unsafe {
        join(w, 0);
        set_drop((*at(&SET, k)).load(Relaxed));
    }
    if event == FUTURE_READ {
        answer(k, w, code)
    } else {
        finish(k)
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
