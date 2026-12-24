//! 문자열을 받아 문자열을 내는 컴포넌트의 코어 모듈: `greet: func(name: string) -> string`
#![no_std]
extern crate alloc as std_alloc;
mod alloc;
mod abi;
use std_alloc::string::String;

#[global_allocator]
static HEAP: alloc::Heap = alloc::Heap;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }

/// 인사말
fn greet(name: String) -> String {
    let mut s = String::with_capacity(name.len() + 8);
    s.push_str("Hello, ");
    s.push_str(&name);
    s.push('!');
    s
}

#[export_name = "greet"]
unsafe extern "C" fn greet_abi(p: *mut u8, n: usize) -> *const abi::Ret { abi::ret_string(greet(abi::arg_string(p, n))) }
#[export_name = "cabi_post_greet"]
unsafe extern "C" fn greet_post(r: *const abi::Ret) { abi::post_string(r) }
