"""WASM 3.0의 명령 전부: 이름, 매개변수 타입, 결과 타입, 본문 (현황표의 원천)."""

def ops():
    out = []   # (갈래, 이름, [매개변수], [결과], 본문 or None)
    def op(cat, name, ps, rs, body=None):
        out.append((cat, name, ps, rs, body))
    for t in ("i32", "i64"):
        c = "정수"
        for o in "clz ctz popcnt extend8_s extend16_s".split() + (["extend32_s"] if t == "i64" else []):
            op(c, f"{t}.{o}", [t], [t])
        for o in "add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr".split():
            op(c, f"{t}.{o}", [t, t], [t])
        op(c, f"{t}.eqz", [t], ["i32"])
        for o in "eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u".split():
            op(c, f"{t}.{o}", [t, t], ["i32"])
    for t in ("f32", "f64"):
        c = "부동소수점"
        for o in "abs neg ceil floor trunc nearest sqrt".split(): op(c, f"{t}.{o}", [t], [t])
        for o in "add sub mul div min max copysign".split(): op(c, f"{t}.{o}", [t, t], [t])
        for o in "eq ne lt gt le ge".split(): op(c, f"{t}.{o}", [t, t], ["i32"])
    c = "변환"
    op(c, "i32.wrap_i64", ["i64"], ["i32"])
    for s in "su":
        op(c, f"i64.extend_i32_{s}", ["i32"], ["i64"])
        for i in ("i32", "i64"):
            for f in ("f32", "f64"):
                op(c, f"{i}.trunc_{f}_{s}", [f], [i]); op(c, f"{i}.trunc_sat_{f}_{s}", [f], [i])
                op(c, f"{f}.convert_{i}_{s}", [i], [f])
    op(c, "f32.demote_f64", ["f64"], ["f32"]); op(c, "f64.promote_f32", ["f32"], ["f64"])
    for a, b in (("i32", "f32"), ("i64", "f64")):
        op(c, f"{a}.reinterpret_{b}", [b], [a]); op(c, f"{b}.reinterpret_{a}", [a], [b])
    c = "메모리"
    for t in ("i32", "i64", "f32", "f64"): op(c, f"{t}.load", ["i32"], [t]); op(c, f"{t}.store", ["i32", t], [])
    for t, ws in (("i32", (8, 16)), ("i64", (8, 16, 32))):
        for w in ws:
            for s in "su": op(c, f"{t}.load{w}_{s}", ["i32"], [t])
            op(c, f"{t}.store{w}", ["i32", t], [])
    op(c, "memory.size", [], ["i32"]); op(c, "memory.grow", ["i32"], ["i32"])
    for o in ("memory.fill", "memory.copy"): op(c, o, ["i32"] * 3, [])
    op(c, "memory.init", ["i32"] * 3, [], "local.get 0 local.get 1 local.get 2 memory.init $d")
    op(c, "data.drop", [], [], "data.drop $d")
    c = "제어"
    op(c, "nop", [], []); op(c, "unreachable", [], []); op(c, "drop", ["i32"], [], "local.get 0 drop")
    op(c, "select", ["i32", "i32", "i32"], ["i32"])
    for t in ("i64", "f32", "f64", "v128"): op(c, f"select ({t})", [t, t, "i32"], [t], "local.get 0 local.get 1 local.get 2 select")
    op(c, "select (ref)", ["funcref", "funcref", "i32"], ["funcref"], "local.get 0 local.get 1 local.get 2 select (result funcref)")
    op(c, "block", ["i32"], ["i32"], "(block (result i32) local.get 0)")
    op(c, "loop", ["i32"], ["i32"], "(loop (if (local.get 0) (then (local.set 0 (i32.sub (local.get 0) (i32.const 1))) (br 1)))) local.get 0")
    op(c, "if", ["i32"], ["i32"], "local.get 0 (if (result i32) (then i32.const 1) (else i32.const 2))")
    op(c, "br", ["i32"], ["i32"], "(block (result i32) local.get 0 br 0)")
    op(c, "br_if", ["i32"], ["i32"], "(block (result i32) i32.const 7 local.get 0 br_if 0)")
    op(c, "br_table", ["i32"], ["i32"], "(block (block local.get 0 br_table 0 1 0) i32.const 1 return) i32.const 2")
    op(c, "return", ["i32"], ["i32"], "local.get 0 return")
    op(c, "call", ["i32"], ["i32"], "local.get 0 call $h")
    op(c, "call_indirect", ["i32", "i32"], ["i32"], "local.get 0 local.get 1 call_indirect $t (type $ii)")
    op(c, "call_ref", ["i32", "(ref null $ii)"], ["i32"], "local.get 0 local.get 1 call_ref $ii")
    op(c, "return_call", ["i32"], ["i32"], "local.get 0 return_call $h")
    op(c, "return_call_indirect", ["i32", "i32"], ["i32"], "local.get 0 local.get 1 return_call_indirect $t (type $ii)")
    op(c, "return_call_ref", ["i32", "(ref null $ii)"], ["i32"], "local.get 0 local.get 1 return_call_ref $ii")
    c = "변수"
    op(c, "local.get", ["i32"], ["i32"], "local.get 0")
    op(c, "local.set", ["i32"], ["i32"], "i32.const 1 local.set 0 local.get 0")
    op(c, "local.tee", ["i32"], ["i32"], "i32.const 1 local.tee 0")
    for t in ("i32", "i64", "f32", "f64", "v128"):
        op(c, f"global.get ({t})", [], [t], f"global.get $g{t}")
        op(c, f"global.set ({t})", [t], [], f"local.get 0 global.set $g{t}")
    c = "표와 참조"
    op(c, "table.get", ["i32"], ["funcref"], "local.get 0 table.get $t")
    op(c, "table.set", ["i32", "funcref"], [], "local.get 0 local.get 1 table.set $t")
    op(c, "table.size", [], ["i32"], "table.size $t")
    op(c, "table.grow", ["funcref", "i32"], ["i32"], "local.get 0 local.get 1 table.grow $t")
    op(c, "table.fill", ["i32", "funcref", "i32"], [], "local.get 0 local.get 1 local.get 2 table.fill $t")
    op(c, "table.copy", ["i32"] * 3, [], "local.get 0 local.get 1 local.get 2 table.copy $t $t")
    op(c, "table.init", ["i32"] * 3, [], "local.get 0 local.get 1 local.get 2 table.init $t $e")
    op(c, "elem.drop", [], [], "elem.drop $e")
    op(c, "ref.null", [], ["funcref"], "ref.null func"); op(c, "ref.func", [], ["funcref"], "ref.func $h")
    op(c, "ref.is_null", ["funcref"], ["i32"])
    op(c, "ref.as_non_null", ["funcref"], ["funcref"])
    op(c, "br_on_null", ["funcref"], ["i32"], "(block local.get 0 br_on_null 0 drop i32.const 1 return) i32.const 0")
    op(c, "br_on_non_null", ["funcref"], ["i32"], "(block (result (ref func)) local.get 0 br_on_non_null 0 i32.const 1 return) drop i32.const 0")
    c = "예외"
    op(c, "throw", ["i32"], [], "local.get 0 throw $x")
    op(c, "throw_ref", ["exnref"], [], "local.get 0 throw_ref")
    op(c, "try_table", ["i32"], ["i32"], "(block (result i32) (try_table (catch $x 0) local.get 0 throw $x) i32.const 1)")
    c = "GC"
    op(c, "ref.eq", ["eqref", "eqref"], ["i32"])
    op(c, "ref.test", ["anyref"], ["i32"], "local.get 0 ref.test (ref $s)")
    op(c, "ref.cast", ["anyref"], ["anyref"], "local.get 0 ref.cast (ref $s)")
    op(c, "br_on_cast", ["anyref"], ["i32"], "(block (result (ref $s)) local.get 0 br_on_cast 0 anyref (ref $s) drop i32.const 1 return) drop i32.const 0")
    op(c, "br_on_cast_fail", ["anyref"], ["i32"], "(block (result anyref) local.get 0 br_on_cast_fail 0 anyref (ref $s) drop i32.const 1 return) drop i32.const 0")
    op(c, "ref.i31", ["i32"], ["i31ref"]); op(c, "i31.get_s", ["i31ref"], ["i32"]); op(c, "i31.get_u", ["i31ref"], ["i32"])
    sn, an = "(ref null $s)", "(ref null $a)"
    op(c, "struct.new", ["i32"], [sn], "local.get 0 struct.new $s"); op(c, "struct.new_default", [], [sn], "struct.new_default $s")
    op(c, "struct.get", [sn], ["i32"], "local.get 0 struct.get $s 0"); op(c, "struct.set", [sn, "i32"], [], "local.get 0 local.get 1 struct.set $s 0")
    op(c, "array.new", ["i32", "i32"], [an], "local.get 0 local.get 1 array.new $a"); op(c, "array.new_default", ["i32"], [an], "local.get 0 array.new_default $a")
    op(c, "array.new_fixed", ["i32"], [an], "local.get 0 array.new_fixed $a 1"); op(c, "array.new_data", ["i32", "i32"], [an], "local.get 0 local.get 1 array.new_data $a $d")
    op(c, "array.get", [an, "i32"], ["i32"], "local.get 0 local.get 1 array.get $a"); op(c, "array.set", [an, "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 array.set $a")
    op(c, "array.len", [an], ["i32"]); op(c, "array.fill", [an, "i32", "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 local.get 3 array.fill $a")
    op(c, "array.copy", [an, "i32", an, "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 local.get 3 local.get 4 array.copy $a $a")
    pn, bn, fn = "(ref null $p)", "(ref null $b)", "(ref null $f)"
    for x in "su":
        op(c, f"struct.get_{x}", [pn], ["i32"], f"local.get 0 struct.get_{x} $p 0")
        op(c, f"array.get_{x}", [bn, "i32"], ["i32"], f"local.get 0 local.get 1 array.get_{x} $b")
    op(c, "struct.set (i8)", [pn, "i32"], [], "local.get 0 local.get 1 struct.set $p 0")
    op(c, "array.set (i8)", [bn, "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 array.set $b")
    op(c, "array.new_elem", ["i32", "i32"], [fn], "local.get 0 local.get 1 array.new_elem $f $e")
    op(c, "array.init_data", [an, "i32", "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 local.get 3 array.init_data $a $d")
    op(c, "array.init_elem", [fn, "i32", "i32", "i32"], [], "local.get 0 local.get 1 local.get 2 local.get 3 array.init_elem $f $e")
    op(c, "extern.convert_any", ["anyref"], ["externref"]); op(c, "any.convert_extern", ["externref"], ["anyref"])
    simd(op)
    return out

def simd(op):
    v = "v128"; c = "SIMD"
    op(c, "v128.const", [], [v], "v128.const i64x2 1 2")
    op(c, "v128.load", ["i32"], [v]); op(c, "v128.store", ["i32", v], [])
    for a in "8x8_s 8x8_u 16x4_s 16x4_u 32x2_s 32x2_u 8_splat 16_splat 32_splat 64_splat 32_zero 64_zero".split(): op(c, f"v128.load{a}", ["i32"], [v])
    for w in (8, 16, 32, 64):
        op(c, f"v128.load{w}_lane", ["i32", v], [v], f"local.get 0 local.get 1 v128.load{w}_lane 0")
        op(c, f"v128.store{w}_lane", ["i32", v], [], f"local.get 0 local.get 1 v128.store{w}_lane 0")
    op(c, "v128.not", [v], [v]); op(c, "v128.any_true", [v], ["i32"]); op(c, "v128.bitselect", [v] * 3, [v])
    for o in "and andnot or xor".split(): op(c, f"v128.{o}", [v, v], [v])
    ty = {"i8x16": "i32", "i16x8": "i32", "i32x4": "i32", "i64x2": "i64", "f32x4": "f32", "f64x2": "f64"}
    for s, t in ty.items():
        op(c, f"{s}.splat", [t], [v])
        for x in (("_s", "_u") if s in ("i8x16", "i16x8") else ("",)): op(c, f"{s}.extract_lane{x}", [v], [t], f"local.get 0 {s}.extract_lane{x} 0")
        op(c, f"{s}.replace_lane", [v, t], [v], f"local.get 0 local.get 1 {s}.replace_lane 0")
    op(c, "i8x16.shuffle", [v, v], [v], "local.get 0 local.get 1 i8x16.shuffle " + " ".join(map(str, range(16))))
    op(c, "i8x16.swizzle", [v, v], [v]); op(c, "i8x16.popcnt", [v], [v])
    for s in list(ty)[:4]:
        for o in ("abs", "neg"): op(c, f"{s}.{o}", [v], [v])
        for o in ("all_true", "bitmask"): op(c, f"{s}.{o}", [v], ["i32"])
        for o in ("shl", "shr_s", "shr_u"): op(c, f"{s}.{o}", [v, "i32"], [v])
        for o in ["add", "sub", "eq", "ne", "lt_s", "gt_s", "le_s", "ge_s"] + (["lt_u", "gt_u", "le_u", "ge_u"] if s != "i64x2" else []): op(c, f"{s}.{o}", [v, v], [v])
        if s != "i8x16": op(c, f"{s}.mul", [v, v], [v])
        if s != "i64x2":
            for o in "min_s min_u max_s max_u".split(): op(c, f"{s}.{o}", [v, v], [v])
        if s in ("i8x16", "i16x8"):
            for o in "add_sat_s add_sat_u sub_sat_s sub_sat_u avgr_u".split(): op(c, f"{s}.{o}", [v, v], [v])
    for s, h in (("i8x16", "i16x8"), ("i16x8", "i32x4")):
        for x in "su": op(c, f"{s}.narrow_{h}_{x}", [v, v], [v])
    for s, h in (("i16x8", "i8x16"), ("i32x4", "i16x8"), ("i64x2", "i32x4")):
        for x in "su":
            if s != "i64x2": op(c, f"{s}.extadd_pairwise_{h}_{x}", [v], [v])
            for hl in ("low", "high"):
                op(c, f"{s}.extend_{hl}_{h}_{x}", [v], [v]); op(c, f"{s}.extmul_{hl}_{h}_{x}", [v, v], [v])
    op(c, "i16x8.q15mulr_sat_s", [v, v], [v]); op(c, "i32x4.dot_i16x8_s", [v, v], [v])
    for s in ("f32x4", "f64x2"):
        for o in "abs neg sqrt ceil floor trunc nearest".split(): op(c, f"{s}.{o}", [v], [v])
        for o in "add sub mul div min max pmin pmax eq ne lt gt le ge".split(): op(c, f"{s}.{o}", [v, v], [v])
    for o in "i32x4.trunc_sat_f32x4_s i32x4.trunc_sat_f32x4_u f32x4.convert_i32x4_s f32x4.convert_i32x4_u i32x4.trunc_sat_f64x2_s_zero i32x4.trunc_sat_f64x2_u_zero f64x2.convert_low_i32x4_s f64x2.convert_low_i32x4_u f32x4.demote_f64x2_zero f64x2.promote_low_f32x4".split():
        op(c, o, [v], [v])
    c = "느슨한 SIMD"
    op(c, "i8x16.relaxed_swizzle", [v, v], [v])
    for o in "i32x4.relaxed_trunc_f32x4_s i32x4.relaxed_trunc_f32x4_u i32x4.relaxed_trunc_f64x2_s_zero i32x4.relaxed_trunc_f64x2_u_zero".split(): op(c, o, [v], [v])
    for s in ("f32x4", "f64x2"):
        for o in ("madd", "nmadd"): op(c, f"{s}.relaxed_{o}", [v] * 3, [v])
        for o in ("min", "max"): op(c, f"{s}.relaxed_{o}", [v, v], [v])
    for s in list(ty)[:4]: op(c, f"{s}.relaxed_laneselect", [v] * 3, [v])
    op(c, "i16x8.relaxed_q15mulr_s", [v, v], [v]); op(c, "i16x8.relaxed_dot_i8x16_i7x16_s", [v, v], [v])
    op(c, "i32x4.relaxed_dot_i8x16_i7x16_add_s", [v] * 3, [v])
