#![no_std]
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

#[link(wasm_import_module = "$root")]
extern "C" {
    #[link_name = "[thread-index]"]
    fn thread_index() -> u32;
    #[link_name = "[thread-new-indirect-v0]"]
    fn thread_new(f: extern "C" fn(u32), arg: u32) -> u32;
    #[link_name = "[thread-resume-later]"]
    fn resume_later(t: u32);
    #[link_name = "[thread-suspend-then-resume]"]
    fn suspend_then_resume(t: u32) -> u32;
}
#[link(wasm_import_module = "[export]$root")]
extern "C" {
    #[link_name = "[task-return]run"]
    fn task_return(x: u32);
}

/// 기다리는 스레드의 번호
static BOSS: AtomicU32 = AtomicU32::new(0);
/// 일꾼이 낸 답
static OUT: AtomicU32 = AtomicU32::new(0);

/// 일꾼 스레드: 제곱을 구해 두고, 기다리는 스레드를 깨운다
extern "C" fn worker(x: u32) {
    OUT.store(x.wrapping_mul(x), Relaxed);
    unsafe { resume_later(BOSS.load(Relaxed)) }
}

/// 비동기 export `run(x)`: 일꾼 스레드를 만들어 `x * x`를 맡기고, 끝날 때까지 멈춰 선다
#[export_name = "[async-lift-stackful]run"]
pub extern "C" fn run(x: u32) {
    unsafe {
        BOSS.store(thread_index(), Relaxed);
        let t = thread_new(worker, x);
        if t == u32::MAX {
            // 스레드를 만들지 못했으면 스스로 한다
            return task_return(x.wrapping_mul(x));
        }
        suspend_then_resume(t);
        task_return(OUT.load(Relaxed));
    }
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
