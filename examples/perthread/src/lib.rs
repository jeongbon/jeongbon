// 스레드마다 인스턴스를 따로 만들고, 스레드마다 섀도 스택과 TLS 구역을 따로 쓰는 모듈.
// 메모리는 모두가 함께 쓴다. 시작 함수(thread_start)가 자리를 하나씩 나누어 준다: wasm-bindgen의 스레드 지원이 하는 일과 같다.
#![no_std]
#![feature(asm_experimental_arch, thread_local)]
use core::arch::{global_asm, naked_asm};
use core::cell::{Cell, UnsafeCell};
use core::sync::atomic::{AtomicU32, Ordering};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

/// 인스턴스(스레드)의 수의 상한
const THREADS: usize = 4;
const STACK: usize = 1024;
const TLS: usize = 16;

/// 스레드 하나의 자리: 섀도 스택 다음에 TLS 구역
#[repr(C, align(16))]
struct Area(UnsafeCell<[u8; STACK + TLS]>);
unsafe impl Sync for Area {}

/// 첫 인스턴스는 링커가 준 스택과 TLS를 쓴다. 나머지 인스턴스의 자리.
static AREAS: [Area; THREADS - 1] = [const { Area(UnsafeCell::new([0; STACK + TLS])) }; THREADS - 1];
/// 지금까지 만들어진 인스턴스의 수
static NEXT: AtomicU32 = AtomicU32::new(0);

global_asm!(".globaltype __stack_pointer, i32", ".functype __wasm_init_tls (i32) -> ()");

/// 새 인스턴스의 자리: TLS 구역의 주소이고, 스택은 그 바로 아래에서 시작한다. 첫 인스턴스면 0.
extern "C" fn thread_area() -> usize {
    let id = NEXT.fetch_add(1, Ordering::Relaxed) as usize;
    if id == 0 {
        return 0;
    }
    match AREAS.get(id - 1) {
        Some(area) => area.0.get() as usize + STACK,
        None => core::arch::wasm32::unreachable(),
    }
}

/// 인스턴스의 시작 함수 (link.py가 `__wasm_init_memory` 다음에 부르게 한다).
/// 스택 포인터를 바꾸므로 컴파일러가 앞뒤에 아무것도 덧붙이지 않게 어셈블리로 쓴다.
#[no_mangle]
#[unsafe(naked)]
unsafe extern "C" fn thread_start() {
    naked_asm!(
        ".local i32",
        "block",
        "call {area}",
        "local.tee 0",
        "i32.eqz",
        "br_if 0",
        "local.get 0",
        "global.set __stack_pointer",
        "local.get 0",
        "call __wasm_init_tls",
        "end_block",
        area = sym thread_area,
    )
}

/// 지금까지 모든 스레드가 부른 `tick`의 수
static TICKS: AtomicU32 = AtomicU32::new(0);

#[no_mangle]
pub extern "C" fn tick() -> u32 {
    TICKS.fetch_add(1, Ordering::Relaxed).wrapping_add(1)
}

/// 이 스레드가 마지막에 물은 수와 그 답
#[thread_local]
static LAST: Cell<(u32, u32)> = Cell::new((2, 8));

/// n의 세제곱. 마지막 답을 TLS에 기억해 둔다.
#[no_mangle]
pub extern "C" fn cube(n: u32) -> u32 {
    let (m, r) = LAST.get();
    if m == n {
        return r;
    }
    let r = n.wrapping_mul(n).wrapping_mul(n);
    LAST.set((n, r));
    r
}

/// n의 k번째 16진 숫자 (0번이 가장 낮은 자리). 숫자들을 스택의 배열에 풀어 놓고 고른다.
#[no_mangle]
pub extern "C" fn digit(n: u32, k: u32) -> u32 {
    let mut ds = [0u32; 8];
    let mut m = n;
    for d in ds.iter_mut() {
        *d = m & 15;
        m >>= 4;
    }
    ds[(k & 7) as usize]
}
