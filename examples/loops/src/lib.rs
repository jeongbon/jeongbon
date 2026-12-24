#![no_std]

#[no_mangle]
pub extern "C" fn max3(a: i32, b: i32, c: i32) -> i32 {
    let m = if a > b { a } else { b };
    if m > c { m } else { c }
}

#[no_mangle]
pub extern "C" fn sum(n: u32) -> u32 {
    let mut s: u32 = 0;
    let mut i: u32 = 1;
    while i <= n {
        s = s.wrapping_add(i);
        i += 1;
    }
    s
}

#[no_mangle]
pub unsafe extern "C" fn asum(p: *const u32, n: usize) -> u32 {
    let mut s: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        s = s.wrapping_add(*p.add(i));
        i += 1;
    }
    s
}

#[no_mangle]
pub unsafe extern "C" fn fill(p: *mut u32, n: usize, v: u32) {
    let mut i: usize = 0;
    while i < n {
        *p.add(i) = v;
        i += 1;
    }
}

#[inline(never)]
fn sq(x: u32) -> u32 {
    x.wrapping_mul(x)
}

#[no_mangle]
pub extern "C" fn sumsq(a: u32, b: u32) -> u32 {
    sq(a).wrapping_add(sq(b))
}

#[no_mangle]
pub extern "C" fn fib(n: u32) -> u32 {
    if n < 2 { n } else { fib(n - 1).wrapping_add(fib(n - 2)) }
}

pub trait Shape {
    fn area(&self) -> u32;
}
pub struct Sq(pub u32);
pub struct Rect(pub u32, pub u32);
impl Shape for Sq {
    fn area(&self) -> u32 { self.0.wrapping_mul(self.0) }
}
impl Rect {
}
impl Shape for Rect {
    fn area(&self) -> u32 { self.0.wrapping_mul(self.1) }
}

#[inline(never)]
fn area_of(s: &dyn Shape) -> u32 {
    s.area()
}

#[no_mangle]
pub extern "C" fn areas(a: u32, b: u32) -> u32 {
    let s = Sq(a);
    let r = Rect(a, b);
    area_of(&s).wrapping_add(area_of(&r))
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
