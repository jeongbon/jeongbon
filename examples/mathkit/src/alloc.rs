//! 크기 등급 할당자: 2의 거듭제곱 등급마다 빈 블록 목록 하나, 없으면 끝에서 떼어 낸다.
//! alloc·dealloc 모두 반복문 없이 끝난다.
//! 알맹이를 밖에 보이는 함수(`jb_alloc`, `jb_dealloc`)로 둔다: 최적화기가 쓰는 쪽에 맞춰 본문을 바꾸지 못하므로,
//! 어느 모듈에 끼워 넣어도 기계어가 같고 증명도 그대로 쓰인다.
use core::alloc::{GlobalAlloc, Layout};
use core::arch::wasm32::{memory_grow, memory_size};

pub struct Heap;

/// 등급별 빈 블록 목록의 머리 (0 = 비었음). 빈 블록의 첫 4바이트가 다음 블록을 가리킨다.
static mut FREE: [usize; 32] = [0; 32];
/// 떼어 준 구간의 끝 (0 = 아직 없음)
static mut TOP: usize = 0;

/// 가장 큰 블록 256 MiB, 메모리 상한 3.5 GiB: 주소 계산이 넘치지 않는다
const MAX_BLOCK: usize = 1 << 28;
const MAX_PAGES: usize = 57344;

/// 크기와 정렬을 합친 필요한 크기. 새 쪽에서 떼면 쪽 경계(64 KiB)까지만 정렬되므로 그보다 큰 정렬은 거절한다
#[inline(always)]
fn need(l: &Layout) -> usize {
    if l.align() > 65536 { usize::MAX } else { l.size().max(l.align()) }
}

#[inline(always)]
fn class(need: usize) -> Option<usize> {
    if need > MAX_BLOCK { return None; }
    Some(32 - (need.max(8) - 1).leading_zeros() as usize)
}

#[no_mangle]
#[inline(never)]
unsafe extern "C" fn jb_alloc(need: usize) -> *mut u8 {
    let Some(c) = class(need) else { return core::ptr::null_mut() };
    let slot = (&raw mut FREE as *mut usize).add(c);
    let h = *slot;
    if h != 0 {
        *slot = *(h as *const usize);
        return h as *mut u8;
    }
    let size = 1usize << c;
    let p = (TOP + size - 1) & !(size - 1);
    let pages = memory_size(0);
    if TOP != 0 && p + size <= pages << 16 {
        TOP = p + size;
        return p as *mut u8;
    }
    let more = (size + 65535) >> 16;
    if pages + more > MAX_PAGES || memory_grow(0, more) == usize::MAX {
        return core::ptr::null_mut();
    }
    let b = pages << 16;
    TOP = b + size;
    b as *mut u8
}

#[no_mangle]
#[inline(never)]
unsafe extern "C" fn jb_dealloc(p: *mut u8, need: usize) {
    let Some(c) = class(need) else { return };
    let slot = (&raw mut FREE as *mut usize).add(c);
    *(p as *mut usize) = *slot;
    *slot = p as usize;
}

unsafe impl GlobalAlloc for Heap {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { jb_alloc(need(&l)) }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { jb_dealloc(p, need(&l)) }
}
