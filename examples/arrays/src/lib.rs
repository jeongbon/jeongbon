//! 배열 둘을 다루는 반복문들. 반복문마다 불변식을 손으로 적지 않는다.
#![no_std]
use core::ptr::{addr_of, addr_of_mut};

const N: usize = 1000;
static mut XS: [u32; N] = [0; N];
static mut YS: [u32; N] = [0; N];

fn xs() -> &'static mut [u32; N] { unsafe { &mut *addr_of_mut!(XS) } }
fn ys() -> &'static mut [u32; N] { unsafe { &mut *addr_of_mut!(YS) } }
fn xr() -> &'static [u32; N] { unsafe { &*addr_of!(XS) } }
fn yr() -> &'static [u32; N] { unsafe { &*addr_of!(YS) } }

#[no_mangle]
pub extern "C" fn fill(v: u32) { for x in xs() { *x = v; } }

#[no_mangle]
pub extern "C" fn iota() { for (i, x) in xs().iter_mut().enumerate() { *x = i as u32; } }

#[no_mangle]
pub extern "C" fn bump(k: u32) { for x in xs() { *x = x.wrapping_add(k); } }

#[no_mangle]
pub extern "C" fn zip() { for i in 0..N { xs()[i] = xs()[i].wrapping_mul(yr()[i]); } }

#[no_mangle]
pub extern "C" fn copy() { for i in 0..N { ys()[i] = xr()[i]; } }

#[no_mangle]
pub extern "C" fn swap() { for i in 0..N { core::mem::swap(&mut xs()[i], &mut ys()[i]); } }

#[no_mangle]
pub extern "C" fn prefix() { let mut s = 0u32; for x in xs() { s = s.wrapping_add(*x); *x = s; } }

#[no_mangle]
pub extern "C" fn rev() { for i in 0..N { ys()[i] = xr()[N - 1 - i]; } }

#[no_mangle]
pub extern "C" fn sum() -> u32 { let mut s = 0u32; for x in xr() { s = s.wrapping_add(*x); } s }

#[no_mangle]
pub extern "C" fn largest() -> u32 { let mut m = 0; for x in xr() { if *x > m { m = *x; } } m }

#[no_mangle]
pub extern "C" fn count(v: u32) -> u32 { let mut c = 0; for x in xr() { if *x == v { c += 1; } } c }

#[no_mangle]
pub extern "C" fn find(v: u32) -> u32 { for i in 0..N { if xr()[i] == v { return i as u32; } } N as u32 }

#[no_mangle]
pub extern "C" fn same() -> u32 { for i in 0..N { if xr()[i] != yr()[i] { return 0; } } 1 }

#[no_mangle]
pub extern "C" fn keep(k: u32) -> u32 {
    let mut j = 0;
    for i in 0..N { let x = xr()[i]; if x < k { ys()[j] = x; j += 1; } }
    j as u32
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
