#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "svc")]
extern "C" {
    #[link_name = "[async-lower]ask"]
    fn ask(x: u32, out: *mut u32) -> u32;
}
#[link(wasm_import_module = "$root")]
extern "C" {
    #[link_name = "[waitable-set-new]"]
    fn set_new() -> u32;
    #[link_name = "[waitable-set-drop]"]
    fn set_drop(set: u32);
    #[link_name = "[waitable-join]"]
    fn join(w: u32, set: u32);
    #[link_name = "[subtask-drop]"]
    fn subtask_drop(t: u32);
    #[link_name = "[context-get-0]"]
    fn context_get() -> u32;
    #[link_name = "[context-set-0]"]
    fn context_set(x: u32);
}
#[link(wasm_import_module = "[export]$root")]
extern "C" {
    #[link_name = "[task-return]run"]
    fn task_return(x: u32);
}

/// `ask`의 답이 올 자리
static OUT: AtomicU32 = AtomicU32::new(0);
/// 기다리는 하위 호출과 그 묶음
static SUB: AtomicU32 = AtomicU32::new(0);
static SET: AtomicU32 = AtomicU32::new(0);

const EXIT: u32 = 0;
const WAIT: u32 = 2;
const RETURNED: u32 = 2;

/// 비동기 export `run(x)`: `ask(x)`를 부르고, 답이 오면 거기에 `x`를 더해 돌려준다
#[export_name = "[async-lift]run"]
pub extern "C" fn run(x: u32) -> u32 {
    let s = unsafe { ask(x, OUT.as_ptr()) };
    if s & 15 == RETURNED {
        unsafe { task_return(OUT.load(Relaxed).wrapping_add(x)) };
        return EXIT;
    }
    unsafe {
        context_set(x);
        let set = set_new();
        join(s >> 4, set);
        SUB.store(s >> 4, Relaxed);
        SET.store(set, Relaxed);
        WAIT | set << 4
    }
}

/// 기다리던 사건이 왔다
#[export_name = "[callback][async-lift]run"]
pub extern "C" fn run_callback(_event: u32, _task: u32, state: u32) -> u32 {
    let set = SET.load(Relaxed);
    if state != RETURNED {
        return WAIT | set << 4;
    }
    unsafe {
        subtask_drop(SUB.load(Relaxed));
        set_drop(set);
        task_return(OUT.load(Relaxed).wrapping_add(context_get()));
    }
    EXIT
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
