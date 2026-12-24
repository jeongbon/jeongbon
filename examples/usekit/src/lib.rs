//! 증명된 라이브러리 `mathkit`을 쓰는 쪽. mathkit의 함수는 다시 증명하지 않는다.
#![no_std]
use mathkit::{gcd, lcm, mean};

/// 칸마다 쌓인 평균
static mut TOTAL: [u32; 16] = [0; 16];

/// 세 수의 최대공약수
#[no_mangle]
pub extern "C" fn gcd3(a: u32, b: u32, c: u32) -> u32 { gcd(gcd(a, b), c) }

/// 세 수의 최소공배수를 두 번에 나눠
#[no_mangle]
pub extern "C" fn lcm_gcd(a: u32, b: u32) -> u32 { lcm(a, b).wrapping_mul(gcd(a, b)) }

/// 두 수의 평균을 `kind`번 칸에 더하고 새 값을 낸다
#[no_mangle]
pub extern "C" fn tally(kind: u32, a: u32, b: u32) -> u32 {
    let s = mean(a, b);
    unsafe {
        let p = (&raw mut TOTAL as *mut u32).add((kind & 15) as usize);
        *p = (*p).wrapping_add(s);
        *p
    }
}
