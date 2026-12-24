-- 자동 생성: Jeongbon.Tool.Gen(#jb_gen). 고치지 않는다.
import Jeongbon.Assemble.Verify
import Jeongbon.Tool.Fn
import Jeongbon.Tool.Split
import CartEx.Lock
import CartEx.Fn.Index
import CartEx.Fn.cart_sum.Body
import CartEx.Fn.alloc_raw_vec_RawVec_cart_Item_grow_one.Body
import CartEx.Fn.alloc_raw_vec_RawVecInner_grow_amortized_cart.Body
import CartEx.Fn.alloc_raw_vec_handle_error.Body
import CartEx.Fn.alloc_raw_vec_RawVec_grow_one_cart.Body
import CartEx.Fn.alloc_raw_vec_RawVecInner_finish_grow_cart.Body
import CartEx.Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc.Body
import CartEx.Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc.Body
import CartEx.Fn.add.Body
import CartEx.Fn.build_sum.Body
import CartEx.Fn.clear.Body
import CartEx.Fn.count_byte.Body
import CartEx.Fn.get.Body
import CartEx.Fn.push.Body
import CartEx.Fn.sort.Body
import CartEx.Fn.core_panicking_panic_bounds_check.Body
import CartEx.Fn.total.Body
import CartEx.Fn.core_panicking_panic_nounwind_fmt.Body
import CartEx.Fn.alloc_raw_vec_capacity_overflow.Body

/-! # 모듈의 조립: 바이트의 디코드·검증, 인스턴스화 계산, 함수마다의 사실 -/

set_option maxRecDepth 1000000

namespace CartEx.Asm
open Jeongbon Jeongbon.Wasm Jeongbon.Rules Jeongbon.Assemble Jeongbon.Decode

def bytes : List Nat := [0, 97, 115, 109, 1, 0, 0, 0, 1, 43, 8, 96, 2, 127, 127, 1, 127, 96, 0, 0, 96, 4, 127, 127, 127, 127, 0, 96, 2, 127, 127, 0, 96, 1, 127, 0, 96, 5, 127, 127, 127, 127, 127, 0, 96, 1, 127, 1, 127, 96, 0, 1, 126, 3, 20, 19, 0, 1, 2, 3, 4, 5, 6, 3, 3, 6, 1, 6, 6, 4, 1, 3, 7, 1, 1, 5, 3, 1, 0, 17, 6, 9, 1, 127, 1, 65, 128, 128, 192, 0, 11, 7, 77, 9, 6, 109, 101, 109, 111, 114, 121, 2, 0, 3, 97, 100, 100, 0, 8, 9, 98, 117, 105, 108, 100, 95, 115, 117, 109, 0, 9, 5, 99, 108, 101, 97, 114, 0, 10, 10, 99, 111, 117, 110, 116, 95, 98, 121, 116, 101, 0, 11, 3, 103, 101, 116, 0, 12, 4, 112, 117, 115, 104, 0, 13, 4, 115, 111, 114, 116, 0, 14, 5, 116, 111, 116, 97, 108, 0, 16, 10, 148, 13, 19, 47, 1, 1, 127, 65, 0, 33, 2, 2, 64, 32, 1, 69, 13, 0, 3, 64, 32, 0, 40, 2, 0, 32, 2, 106, 33, 2, 32, 0, 65, 4, 106, 33, 0, 32, 1, 65, 127, 106, 34, 1, 13, 0, 11, 11, 32, 2, 11, 89, 1, 2, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 0, 36, 128, 128, 128, 128, 0, 32, 0, 65, 8, 106, 65, 172, 128, 192, 128, 0, 65, 0, 40, 2, 172, 128, 192, 128, 0, 65, 8, 16, 130, 128, 128, 128, 0, 2, 64, 32, 0, 40, 2, 8, 34, 1, 65, 127, 70, 13, 0, 32, 1, 32, 0, 40, 2, 12, 16, 131, 128, 128, 128, 0, 0, 11, 32, 0, 65, 16, 106, 36, 128, 128, 128, 128, 0, 11, 158, 1, 1, 2, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 4, 36, 128, 128, 128, 128, 0, 32, 4, 65, 4, 106, 32, 1, 40, 2, 0, 34, 5, 32, 1, 40, 2, 4, 32, 5, 65, 1, 116, 34, 5, 32, 2, 65, 1, 106, 34, 2, 32, 5, 32, 2, 75, 27, 34, 2, 65, 4, 32, 2, 65, 4, 75, 27, 34, 2, 32, 3, 16, 133, 128, 128, 128, 0, 2, 64, 2, 64, 32, 4, 40, 2, 4, 69, 13, 0, 32, 4, 40, 2, 12, 33, 1, 32, 4, 40, 2, 8, 33, 2, 12, 1, 11, 32, 4, 40, 2, 8, 33, 3, 32, 1, 32, 2, 54, 2, 0, 32, 1, 32, 3, 54, 2, 4, 65, 127, 33, 2, 11, 32, 0, 32, 1, 54, 2, 4, 32, 0, 32, 2, 54, 2, 0, 32, 4, 65, 16, 106, 36, 128, 128, 128, 128, 0, 11, 24, 0, 2, 64, 32, 0, 69, 13, 0, 16, 145, 128, 128, 128, 0, 0, 11, 16, 146, 128, 128, 128, 0, 0, 11, 81, 1, 1, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 1, 36, 128, 128, 128, 128, 0, 32, 1, 65, 8, 106, 32, 0, 32, 0, 40, 2, 0, 65, 4, 16, 130, 128, 128, 128, 0, 2, 64, 32, 1, 40, 2, 8, 34, 0, 65, 127, 70, 13, 0, 32, 0, 32, 1, 40, 2, 12, 16, 131, 128, 128, 128, 0, 0, 11, 32, 1, 65, 16, 106, 36, 128, 128, 128, 128, 0, 11, 186, 1, 2, 2, 127, 1, 126, 65, 1, 33, 5, 65, 4, 33, 6, 2, 64, 2, 64, 32, 4, 173, 32, 3, 173, 126, 34, 7, 66, 32, 136, 167, 13, 0, 32, 7, 167, 34, 3, 65, 252, 255, 255, 255, 7, 75, 13, 0, 2, 64, 2, 64, 2, 64, 2, 64, 32, 1, 69, 13, 0, 32, 3, 16, 134, 128, 128, 128, 0, 34, 6, 69, 13, 1, 2, 64, 32, 1, 32, 4, 108, 34, 5, 69, 13, 0, 32, 6, 32, 2, 32, 5, 252, 10, 0, 0, 11, 32, 2, 32, 5, 16, 135, 128, 128, 128, 0, 12, 2, 11, 2, 64, 32, 3, 13, 0, 65, 4, 33, 6, 12, 2, 11, 32, 3, 16, 134, 128, 128, 128, 0, 34, 6, 13, 1, 11, 32, 0, 65, 4, 54, 2, 4, 12, 1, 11, 32, 0, 32, 6, 54, 2, 4, 65, 0, 33, 5, 11, 65, 8, 33, 6, 12, 1, 11, 65, 0, 33, 3, 11, 32, 0, 32, 6, 106, 32, 3, 54, 2, 0, 32, 0, 32, 5, 54, 2, 0, 11, 212, 1, 1, 4, 127, 65, 0, 33, 1, 2, 64, 2, 64, 2, 64, 32, 0, 65, 128, 128, 128, 128, 1, 75, 13, 0, 65, 32, 32, 0, 65, 8, 32, 0, 65, 8, 75, 27, 65, 127, 106, 103, 107, 34, 2, 65, 2, 116, 34, 1, 40, 2, 200, 128, 192, 128, 0, 34, 0, 13, 1, 65, 1, 32, 2, 116, 33, 0, 65, 0, 33, 1, 65, 0, 40, 2, 196, 128, 192, 128, 0, 33, 2, 63, 0, 33, 3, 2, 64, 32, 2, 69, 13, 0, 32, 0, 32, 2, 106, 65, 127, 106, 65, 0, 32, 0, 107, 113, 34, 2, 32, 0, 106, 34, 4, 32, 3, 65, 16, 116, 77, 13, 3, 11, 32, 3, 32, 0, 65, 255, 255, 3, 106, 65, 16, 118, 34, 2, 106, 65, 128, 192, 3, 75, 13, 0, 32, 2, 64, 0, 65, 127, 70, 13, 0, 65, 0, 32, 3, 65, 16, 116, 34, 1, 32, 0, 106, 54, 2, 196, 128, 192, 128, 0, 11, 32, 1, 15, 11, 32, 1, 65, 200, 128, 192, 128, 0, 106, 32, 0, 40, 2, 0, 54, 2, 0, 32, 0, 15, 11, 65, 0, 32, 4, 54, 2, 196, 128, 192, 128, 0, 32, 2, 11, 61, 0, 2, 64, 32, 1, 65, 128, 128, 128, 128, 1, 75, 13, 0, 32, 0, 65, 32, 32, 1, 65, 8, 32, 1, 65, 8, 75, 27, 65, 127, 106, 103, 107, 65, 2, 116, 34, 1, 40, 2, 200, 128, 192, 128, 0, 54, 2, 0, 32, 1, 32, 0, 54, 2, 200, 128, 192, 128, 0, 11, 11, 79, 1, 2, 127, 2, 64, 65, 0, 40, 2, 180, 128, 192, 128, 0, 34, 2, 65, 0, 40, 2, 172, 128, 192, 128, 0, 71, 13, 0, 16, 129, 128, 128, 128, 0, 11, 65, 0, 40, 2, 176, 128, 192, 128, 0, 32, 2, 65, 3, 116, 106, 34, 3, 32, 1, 54, 2, 4, 32, 3, 32, 0, 54, 2, 0, 65, 0, 32, 2, 65, 1, 106, 54, 2, 180, 128, 192, 128, 0, 11, 212, 1, 1, 6, 127, 35, 128, 128, 128, 128, 0, 65, 16, 107, 34, 1, 36, 128, 128, 128, 128, 0, 65, 0, 33, 2, 32, 1, 65, 0, 54, 2, 12, 32, 1, 66, 128, 128, 128, 128, 192, 0, 55, 2, 4, 2, 64, 2, 64, 32, 0, 69, 13, 0, 65, 0, 33, 3, 65, 4, 33, 4, 65, 0, 33, 5, 3, 64, 2, 64, 32, 2, 32, 5, 71, 13, 0, 32, 1, 65, 4, 106, 16, 132, 128, 128, 128, 0, 32, 1, 40, 2, 8, 33, 4, 32, 1, 40, 2, 4, 33, 5, 11, 32, 4, 32, 3, 106, 32, 2, 54, 2, 0, 32, 1, 32, 2, 65, 1, 106, 34, 6, 54, 2, 12, 32, 3, 65, 4, 106, 33, 3, 32, 6, 33, 2, 32, 0, 32, 6, 71, 13, 0, 11, 32, 1, 40, 2, 8, 34, 3, 32, 0, 16, 128, 128, 128, 128, 0, 33, 2, 32, 1, 40, 2, 4, 34, 6, 69, 13, 1, 32, 3, 32, 6, 65, 2, 116, 16, 135, 128, 128, 128, 0, 12, 1, 11, 65, 4, 65, 0, 16, 128, 128, 128, 128, 0, 33, 2, 11, 32, 1, 65, 16, 106, 36, 128, 128, 128, 128, 0, 32, 2, 11, 68, 1, 1, 127, 2, 64, 65, 0, 40, 2, 172, 128, 192, 128, 0, 34, 0, 69, 13, 0, 65, 0, 40, 2, 176, 128, 192, 128, 0, 32, 0, 65, 3, 116, 16, 135, 128, 128, 128, 0, 11, 65, 0, 66, 128, 128, 128, 128, 192, 0, 55, 2, 172, 128, 192, 128, 0, 65, 0, 65, 0, 54, 2, 180, 128, 192, 128, 0, 11, 50, 1, 3, 127, 65, 0, 33, 1, 65, 85, 33, 2, 3, 64, 32, 1, 32, 0, 32, 2, 65, 171, 128, 192, 128, 0, 106, 45, 0, 0, 70, 106, 33, 1, 32, 2, 65, 1, 106, 34, 3, 33, 2, 32, 3, 13, 0, 11, 32, 1, 11, 47, 1, 1, 127, 65, 0, 33, 1, 2, 64, 32, 0, 65, 0, 40, 2, 192, 128, 192, 128, 0, 79, 13, 0, 65, 0, 40, 2, 188, 128, 192, 128, 0, 32, 0, 65, 2, 116, 106, 40, 2, 0, 33, 1, 11, 32, 1, 11, 76, 1, 1, 127, 2, 64, 65, 0, 40, 2, 192, 128, 192, 128, 0, 34, 1, 65, 0, 40, 2, 184, 128, 192, 128, 0, 71, 13, 0, 65, 184, 128, 192, 128, 0, 16, 132, 128, 128, 128, 0, 11, 65, 0, 32, 1, 65, 1, 106, 54, 2, 192, 128, 192, 128, 0, 65, 0, 40, 2, 188, 128, 192, 128, 0, 32, 1, 65, 2, 116, 106, 32, 0, 54, 2, 0, 11, 168, 1, 1, 8, 127, 2, 64, 2, 64, 65, 0, 40, 2, 192, 128, 192, 128, 0, 34, 0, 65, 2, 73, 13, 0, 65, 0, 40, 2, 188, 128, 192, 128, 0, 34, 1, 33, 2, 65, 1, 33, 3, 3, 64, 32, 3, 65, 1, 106, 33, 4, 32, 1, 32, 3, 65, 2, 116, 106, 40, 2, 0, 33, 5, 32, 2, 33, 6, 2, 64, 3, 64, 32, 6, 40, 2, 0, 34, 7, 32, 5, 77, 13, 1, 32, 6, 65, 4, 106, 32, 7, 54, 2, 0, 32, 6, 65, 124, 106, 33, 6, 32, 3, 65, 127, 106, 34, 3, 13, 0, 11, 65, 0, 33, 3, 11, 32, 3, 32, 0, 79, 13, 2, 32, 1, 32, 3, 65, 2, 116, 106, 32, 5, 54, 2, 0, 32, 2, 65, 4, 106, 33, 2, 32, 4, 33, 3, 32, 4, 32, 0, 71, 13, 0, 11, 11, 15, 11, 32, 3, 32, 0, 16, 143, 128, 128, 128, 0, 0, 11, 9, 0, 16, 145, 128, 128, 128, 0, 0, 11, 80, 2, 2, 127, 1, 126, 2, 64, 65, 0, 40, 2, 180, 128, 192, 128, 0, 34, 0, 13, 0, 66, 0, 15, 11, 65, 0, 40, 2, 176, 128, 192, 128, 0, 33, 1, 66, 0, 33, 2, 3, 64, 32, 1, 65, 4, 106, 53, 2, 0, 32, 1, 53, 2, 0, 126, 32, 2, 124, 33, 2, 32, 1, 65, 8, 106, 33, 1, 32, 0, 65, 127, 106, 34, 0, 13, 0, 11, 32, 2, 11, 3, 0, 0, 11, 9, 0, 16, 145, 128, 128, 128, 0, 0, 11, 11, 84, 2, 0, 65, 128, 128, 192, 0, 11, 43, 112, 114, 111, 111, 102, 115, 32, 97, 114, 101, 32, 112, 114, 111, 103, 114, 97, 109, 115, 32, 97, 110, 100, 32, 112, 114, 111, 103, 114, 97, 109, 115, 32, 97, 114, 101, 32, 112, 114, 111, 111, 102, 115, 0, 65, 172, 128, 192, 0, 11, 24, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 157, 7, 4, 110, 97, 109, 101, 0, 10, 9, 99, 97, 114, 116, 46, 119, 97, 115, 109, 1, 226, 6, 19, 0, 27, 95, 82, 78, 118, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 51, 115, 117, 109, 1, 90, 95, 82, 78, 118, 77, 115, 55, 95, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 73, 78, 116, 66, 53, 95, 54, 82, 97, 119, 86, 101, 99, 78, 116, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 52, 73, 116, 101, 109, 69, 56, 103, 114, 111, 119, 95, 111, 110, 101, 66, 79, 95, 2, 91, 95, 82, 78, 118, 77, 115, 56, 95, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 78, 116, 66, 53, 95, 49, 49, 82, 97, 119, 86, 101, 99, 73, 110, 110, 101, 114, 49, 52, 103, 114, 111, 119, 95, 97, 109, 111, 114, 116, 105, 122, 101, 100, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 3, 48, 95, 82, 78, 118, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 49, 50, 104, 97, 110, 100, 108, 101, 95, 101, 114, 114, 111, 114, 4, 81, 95, 82, 78, 118, 77, 115, 55, 95, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 73, 78, 116, 66, 53, 95, 54, 82, 97, 119, 86, 101, 99, 109, 69, 56, 103, 114, 111, 119, 95, 111, 110, 101, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 5, 88, 95, 82, 78, 118, 77, 115, 56, 95, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 78, 116, 66, 53, 95, 49, 49, 82, 97, 119, 86, 101, 99, 73, 110, 110, 101, 114, 49, 49, 102, 105, 110, 105, 115, 104, 95, 103, 114, 111, 119, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 6, 98, 95, 82, 78, 118, 88, 78, 116, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 78, 116, 78, 116, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 53, 97, 108, 108, 111, 99, 54, 103, 108, 111, 98, 97, 108, 49, 49, 71, 108, 111, 98, 97, 108, 65, 108, 108, 111, 99, 53, 97, 108, 108, 111, 99, 7, 100, 95, 82, 78, 118, 88, 78, 116, 67, 115, 99, 88, 68, 71, 97, 87, 88, 84, 97, 83, 112, 95, 52, 99, 97, 114, 116, 53, 97, 108, 108, 111, 99, 78, 116, 66, 50, 95, 52, 72, 101, 97, 112, 78, 116, 78, 116, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 53, 97, 108, 108, 111, 99, 54, 103, 108, 111, 98, 97, 108, 49, 49, 71, 108, 111, 98, 97, 108, 65, 108, 108, 111, 99, 55, 100, 101, 97, 108, 108, 111, 99, 8, 3, 97, 100, 100, 9, 9, 98, 117, 105, 108, 100, 95, 115, 117, 109, 10, 5, 99, 108, 101, 97, 114, 11, 10, 99, 111, 117, 110, 116, 95, 98, 121, 116, 101, 12, 3, 103, 101, 116, 13, 4, 112, 117, 115, 104, 14, 4, 115, 111, 114, 116, 15, 54, 95, 82, 78, 118, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 57, 112, 97, 110, 105, 99, 107, 105, 110, 103, 49, 56, 112, 97, 110, 105, 99, 95, 98, 111, 117, 110, 100, 115, 95, 99, 104, 101, 99, 107, 16, 5, 116, 111, 116, 97, 108, 17, 54, 95, 82, 78, 118, 78, 116, 67, 115, 122, 109, 90, 122, 114, 107, 65, 54, 68, 67, 95, 52, 99, 111, 114, 101, 57, 112, 97, 110, 105, 99, 107, 105, 110, 103, 49, 56, 112, 97, 110, 105, 99, 95, 110, 111, 117, 110, 119, 105, 110, 100, 95, 102, 109, 116, 18, 53, 95, 82, 78, 118, 78, 116, 67, 115, 106, 71, 80, 76, 87, 113, 118, 106, 89, 107, 71, 95, 53, 97, 108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 49, 55, 99, 97, 112, 97, 99, 105, 116, 121, 95, 111, 118, 101, 114, 102, 108, 111, 119, 7, 18, 1, 0, 15, 95, 95, 115, 116, 97, 99, 107, 95, 112, 111, 105, 110, 116, 101, 114, 9, 17, 2, 0, 7, 46, 114, 111, 100, 97, 116, 97, 1, 5, 46, 100, 97, 116, 97, 0, 78, 9, 112, 114, 111, 100, 117, 99, 101, 114, 115, 2, 8, 108, 97, 110, 103, 117, 97, 103, 101, 1, 4, 82, 117, 115, 116, 0, 12, 112, 114, 111, 99, 101, 115, 115, 101, 100, 45, 98, 121, 1, 5, 114, 117, 115, 116, 99, 30, 49, 46, 49, 48, 48, 46, 49, 32, 40, 50, 48, 100, 100, 100, 48, 49, 55, 49, 32, 50, 48, 50, 54, 45, 49, 49, 45, 50, 53, 41, 0, 148, 1, 15, 116, 97, 114, 103, 101, 116, 95, 102, 101, 97, 116, 117, 114, 101, 115, 8, 43, 11, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 43, 15, 98, 117, 108, 107, 45, 109, 101, 109, 111, 114, 121, 45, 111, 112, 116, 43, 22, 99, 97, 108, 108, 45, 105, 110, 100, 105, 114, 101, 99, 116, 45, 111, 118, 101, 114, 108, 111, 110, 103, 43, 10, 109, 117, 108, 116, 105, 118, 97, 108, 117, 101, 43, 15, 109, 117, 116, 97, 98, 108, 101, 45, 103, 108, 111, 98, 97, 108, 115, 43, 19, 110, 111, 110, 116, 114, 97, 112, 112, 105, 110, 103, 45, 102, 112, 116, 111, 105, 110, 116, 43, 15, 114, 101, 102, 101, 114, 101, 110, 99, 101, 45, 116, 121, 112, 101, 115, 43, 8, 115, 105, 103, 110, 45, 101, 120, 116]
#jb_split bytes

noncomputable abbrev M : module := bytes.M

/-- 함수의 이름과 번호 -/
def fnames : List (String × Nat) := [("cart_sum", 0), ("alloc_raw_vec_RawVec_cart_Item_grow_one", 1), ("alloc_raw_vec_RawVecInner_grow_amortized_cart", 2), ("alloc_raw_vec_handle_error", 3), ("alloc_raw_vec_RawVec_grow_one_cart", 4), ("alloc_raw_vec_RawVecInner_finish_grow_cart", 5), ("cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc", 6), ("cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc", 7), ("add", 8), ("build_sum", 9), ("clear", 10), ("count_byte", 11), ("get", 12), ("push", 13), ("sort", 14), ("core_panicking_panic_bounds_check", 15), ("total", 16), ("core_panicking_panic_nounwind_fmt", 17), ("alloc_raw_vec_capacity_overflow", 18)]

/-- 내보낸 함수: 이름과 번호 -/
def exports : List (String × Nat) := [("add", 8), ("build_sum", 9), ("clear", 10), ("count_byte", 11), ("get", 12), ("push", 13), ("sort", 14), ("total", 16)]

theorem bytes_eq : (Bytes.toList Lock.bytes).map (·.toNat) = bytes := by kernel_rfl

/-- 함수마다 매개변수와 결과 타입 -/
def tys : List (List valtype × List valtype) := [
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], [(@Jeongbon.Wasm.valtype.I32)]),
  ([(@Jeongbon.Wasm.valtype.I32)], []),
  ([], []),
  ([(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)], []),
  ([], [(@Jeongbon.Wasm.valtype.I64)]),
  ([], []),
  ([], [])]

theorem inst : (cinst (S0 M) (ixOf M) M).isSome = true := by kernel_rfl
theorem code : cI M = (itemsOf M).flatMap Item.code ++ startInstrs (startOf M) := by kernel_rfl
theorem bootOk : bootB M = true := by kernel_rfl
theorem tysOk : tysB M tys = true := by kernel_rfl
theorem linkOk : linkTB bytes.MT M = true := by kernel_rfl

theorem fn_cart_sum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[0]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cart_sum.ty Fn.Index.cart_sum) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.cart_sum.body Fn.Index.cart_sum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 0) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_RawVec_cart_Item_grow_one {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[1]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_RawVec_cart_Item_grow_one.ty Fn.Index.alloc_raw_vec_RawVec_cart_Item_grow_one) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.alloc_raw_vec_RawVec_cart_Item_grow_one.body Fn.Index.alloc_raw_vec_RawVec_cart_Item_grow_one) [] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 1) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_RawVecInner_grow_amortized_cart {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[2]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_RawVecInner_grow_amortized_cart.ty Fn.Index.alloc_raw_vec_RawVecInner_grow_amortized_cart) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.alloc_raw_vec_RawVecInner_grow_amortized_cart.body Fn.Index.alloc_raw_vec_RawVecInner_grow_amortized_cart) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 2) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_handle_error {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[3]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_handle_error.ty Fn.Index.alloc_raw_vec_handle_error) []
      (Fn.alloc_raw_vec_handle_error.body Fn.Index.alloc_raw_vec_handle_error) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 3) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_RawVec_grow_one_cart {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[4]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_RawVec_grow_one_cart.ty Fn.Index.alloc_raw_vec_RawVec_grow_one_cart) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.alloc_raw_vec_RawVec_grow_one_cart.body Fn.Index.alloc_raw_vec_RawVec_grow_one_cart) [(@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 4) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_RawVecInner_finish_grow_cart {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[5]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_RawVecInner_finish_grow_cart.ty Fn.Index.alloc_raw_vec_RawVecInner_finish_grow_cart) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)]
      (Fn.alloc_raw_vec_RawVecInner_finish_grow_cart.body Fn.Index.alloc_raw_vec_RawVecInner_finish_grow_cart) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 5) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[6]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc.ty Fn.Index.cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc.body Fn.Index.cart_alloc_Heap_core_alloc_global_GlobalAlloc_alloc) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 6) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[7]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc.ty Fn.Index.cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc) []
      (Fn.cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc.body Fn.Index.cart_alloc_Heap_core_alloc_global_GlobalAlloc_dealloc) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 7) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_add {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[8]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.add.ty Fn.Index.add) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.add.body Fn.Index.add) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 8) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_build_sum {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[9]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.build_sum.ty Fn.Index.build_sum) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.build_sum.body Fn.Index.build_sum) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 9) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_clear {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[10]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.clear.ty Fn.Index.clear) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.clear.body Fn.Index.clear) [] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 10) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_count_byte {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[11]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.count_byte.ty Fn.Index.count_byte) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.count_byte.body Fn.Index.count_byte) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 11) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_get {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[12]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.get.ty Fn.Index.get) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.get.body Fn.Index.get) [(@Jeongbon.Wasm.valtype.I32)] [(@Jeongbon.Wasm.valtype.I32)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 12) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_push {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[13]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.push.ty Fn.Index.push) [(@Jeongbon.Wasm.valtype.I32)]
      (Fn.push.body Fn.Index.push) [(@Jeongbon.Wasm.valtype.I32)] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 13) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_sort {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[14]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.sort.ty Fn.Index.sort) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)]
      (Fn.sort.body Fn.Index.sort) [] [] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 14) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_core_panicking_panic_bounds_check {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[15]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.core_panicking_panic_bounds_check.ty Fn.Index.core_panicking_panic_bounds_check) []
      (Fn.core_panicking_panic_bounds_check.body Fn.Index.core_panicking_panic_bounds_check) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32)] [] [] :=
  fnFacts_of (k := 15) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_total {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[16]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.total.ty Fn.Index.total) [(@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I32), (@Jeongbon.Wasm.valtype.I64)]
      (Fn.total.body Fn.Index.total) [] [(@Jeongbon.Wasm.valtype.I64)] [some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I32) (@Jeongbon.Wasm.uN.«%» _ 0)), some (@Jeongbon.Wasm.val.CONST (@Jeongbon.Wasm.numtype.I64) (@Jeongbon.Wasm.uN.«%» _ 0))] :=
  fnFacts_of (k := 16) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_core_panicking_panic_nounwind_fmt {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[17]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.core_panicking_panic_nounwind_fmt.ty Fn.Index.core_panicking_panic_nounwind_fmt) []
      (Fn.core_panicking_panic_nounwind_fmt.body Fn.Index.core_panicking_panic_nounwind_fmt) [] [] [] :=
  fnFacts_of (k := 17) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem fn_alloc_raw_vec_capacity_overflow {S : store} (hS : S.FUNCS = (cS M).FUNCS) (hw : store.wf S) :
    ∃ fi, S.FUNCS[18]? = some fi ∧ fi.MODULE = cM M ∧ FnFacts fi (Fn.alloc_raw_vec_capacity_overflow.ty Fn.Index.alloc_raw_vec_capacity_overflow) []
      (Fn.alloc_raw_vec_capacity_overflow.body Fn.Index.alloc_raw_vec_capacity_overflow) [] [] [] :=
  fnFacts_of (k := 18) (cshape inst) tysOk (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) hS hw

theorem mem0 : (cM M).MEMS[0]? = some 0 := by kernel_rfl

end CartEx.Asm
