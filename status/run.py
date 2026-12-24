#!/usr/bin/env python3
"""지원 현황표: 명령마다 함수 하나짜리 WASM을 만들고, 증명 엔진(`jb_fn` + `wpe_run`)이 실제로 넘는지를 잰다.

  status/run.py            모두 재고 docs/status.md를 쓴다 (갈래마다 되는 것과 할 일). 중간 파일은 _build/status/. 환경 변수 JOBS=3
  status/run.py 이름 …     그 명령(또는 갈래)만 시험하고 오류를 그대로 보여 준다
"""
import collections, os, pathlib, re, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "status"))
from ops import ops
W = ROOT / "_build" / "status"
JOBS = int(os.environ.get("JOBS", "3"))
PER = int(os.environ.get("PER", "24"))
HEAD = """(module
  (type $ii (func (param i32) (result i32)))
  (type $s (struct (field (mut i32))))
  (type $a (array (mut i32)))
  (type $b (array (mut i8)))
  (type $p (struct (field (mut i8))))
  (type $f (array (mut funcref)))
  (memory 1) (table $t 4 funcref)
  (global $gi32 (mut i32) (i32.const 0)) (global $gi64 (mut i64) (i64.const 0))
  (global $gf32 (mut f32) (f32.const 0)) (global $gf64 (mut f64) (f64.const 0))
  (global $gv128 (mut v128) (v128.const i64x2 0 0))
  (tag $x (param i32))
  (data $d "abcd") (elem $e func $h) (elem (table $t) (i32.const 0) func $h)
  (func $h (export "h0") (type $ii) local.get 0)
"""

def extra(cat, name, ps, rs, body):
    """시험에 더하는 전제: 주소가 메모리 안, 전역 변수에 값이 있음. (전제 목록, 유령 변수)"""
    if name == "data.drop": return ["DataOk S m (.«%» 0)"], ""
    if name == "memory.init": return ["a0 < 256", "a1 < 256", "a2 < 256", "a1 + a2 ≤ (sdbytes S m (.«%» 0)).length"], ""
    if cat == "메모리" or (cat == "SIMD" and ("load" in name or "store" in name)):
        return [f"a{i} < 256" for i, p in enumerate(ps) if p == "i32"], ""
    if name.startswith("table."):
        t = ["TabOk S m (.«%» 0)"]
        rng = {"table.get": ["a0 < stlen S m (.«%» 0)"], "table.set": ["a0 < stlen S m (.«%» 0)"],
               "table.fill": ["a0 + a2 ≤ stlen S m (.«%» 0)"], "table.copy": ["a0 + a2 ≤ stlen S m (.«%» 0)", "a1 + a2 ≤ stlen S m (.«%» 0)"],
               "table.init": ["a0 + a2 ≤ stlen S m (.«%» 0)", "a1 + a2 ≤ (serefs S m (.«%» 0)).length"]}.get(name, [])
        return t + rng + [f"a{i} < 256" for i, p in enumerate(ps) if p == "i32" and rng], ""
    if name == "throw_ref": return ["a0 = .«REF.EXN_ADDR» e"], "(e : addr)"
    if name in ("throw", "try_table"): return ["TagOk S m (.«%» 0) ta 1"], "(ta : tagaddr)"
    if name == "elem.drop": return ["ElemOk S m (.«%» 0)"], ""
    # 넘겨 부르기: 표의 칸이나 참조가 `h0`를 가리킨다
    if name.endswith("call_indirect"):
        return ["m.FUNCS[Fn.h0.no]? = some b", "stable S m (.«%» 0) = some t", "t.REFS[a1]? = some (.«REF.FUNC_ADDR» b)",
                "CastOk S m (.«REF.FUNC_ADDR» b) (.REF (some .NULL) (typeuse._IDX (uN.«%» 0)).to_heaptype)"], "(t : tableinst) (b : addr)"
    if name.endswith("call_ref"): return ["m.FUNCS[Fn.h0.no]? = some b", "a1 = .«REF.FUNC_ADDR» b"], "(b : addr)"
    if name.startswith("i31.get"): return ["a0 = .«REF.I31_NUM» (.«%» i)"], "(i : Nat)"
    if name == "any.convert_extern": return ["a0 = .«REF.EXTERN» r"], "(r : ref)"
    if name == "ref.cast": return ["CastOk S m a0 (.REF none (._IDX (.«%» 1)))"], ""
    # 구조체와 배열: 모듈의 형, 가리키는 인스턴스와 칸
    if name.startswith("struct."):
        i8 = name[-2:] in ("_s", "_u") or "i8" in name
        t = ["StTy m (.«%» 4) [(some .MUT, .I8)]" if i8 else "StTy m (.«%» 1) [(some .MUT, .I32)]"]
        if "new" in name: return t, ""
        fd = ["si.FIELDS[0]? = some (.PACK .I8 (.«%» k))", "k < 2 ^ 8"] if i8 else ["si.FIELDS[0]? = some (.CONST .I32 (.«%» k))", "k < 2 ^ 32"]
        return t + ["a0 = .«REF.STRUCT_ADDR» p", "S.STRUCTS[p]? = some si"] + fd + ["0 < si.FIELDS.length"], "(p k : Nat) (si : structinst)"
    if name.startswith("array."):
        i8 = name[-2:] in ("_s", "_u") or "i8" in name
        t = ["ArrTy m (.«%» 5) (some .MUT) (.REF (some .NULL) .FUNC)" if "elem" in name else "ArrTy m (.«%» 3) (some .MUT) .I8" if i8 else "ArrTy m (.«%» 2) (some .MUT) .I32"]
        if name == "array.new_data": return t + ["DataOk S m (.«%» 0)", "a0 + a1 * 4 ≤ (sdbytes S m (.«%» 0)).length"], ""
        if name == "array.new_elem": return t + ["ElemOk S m (.«%» 0)", "a0 + a1 ≤ (serefs S m (.«%» 0)).length"], ""
        if "new" in name: return t, ""
        o = ["a0 = .«REF.ARRAY_ADDR» p", "S.ARRAYS[p]? = some ai", "ai.FIELDS.length < 2 ^ 32"]; g = "(p k : Nat) (ai : arrayinst)"
        if name == "array.len": return o, g
        if name.startswith("array.get"): return t + o + (["ai.FIELDS[a1]? = some (.PACK .I8 (.«%» k))", "k < 2 ^ 8"] if i8 else ["ai.FIELDS[a1]? = some (.CONST .I32 (.«%» k))", "k < 2 ^ 32"]), g
        if name.startswith("array.set"): return t + o + ["a1 < ai.FIELDS.length"], g
        if name == "array.fill": return t + o + ["a1 + a3 ≤ ai.FIELDS.length"], g
        if name == "array.init_data": return t + o + ["a1 + a3 ≤ ai.FIELDS.length", "DataOk S m (.«%» 0)", "a2 + a3 * 4 ≤ (sdbytes S m (.«%» 0)).length", "(sdbytes S m (.«%» 0)).length < 2 ^ 32"], g
        if name == "array.init_elem": return t + o + ["a1 + a3 ≤ ai.FIELDS.length", "a2 + a3 ≤ (serefs S m (.«%» 0)).length", "(serefs S m (.«%» 0)).length < 2 ^ 32"], g
        if name == "array.copy": return t + o + ["a1 + a4 ≤ ai.FIELDS.length", "a2 = .«REF.ARRAY_ADDR» q", "S.ARRAYS[q]? = some bi", "bi.FIELDS.length < 2 ^ 32", "a3 + a4 ≤ bi.FIELDS.length",
            "FldsOk .I32 .I32 bi.FIELDS"], "(p q : Nat) (ai bi : arrayinst)"
    if name.startswith("global."):
        k = ["i32", "i64", "f32", "f64", "v128"].index(name[12:-1])
        v = {"i32": ".CONST .I32 (.«%» g)", "i64": ".CONST .I64 (.«%» g)", "f32": ".CONST .F32 g", "f64": ".CONST .F64 g", "v128": ".VCONST .V128 g"}[name[12:-1]]
        t = {"i32": "Nat", "i64": "Nat", "f32": "num_ .F32", "f64": "num_ .F64", "v128": "vec_ .V128"}[name[12:-1]]
        return [f"sgval S m (.«%» {k}) = some ({v})"], f"(g : {t})"
    return [], ""

# 예외를 던지는 명령의 조건, 루프의 힌트(불변식)
THROWS = {"throw": "S'.EXNS[x]? = some ⟨ta, args⟩", "throw_ref": "S' = S ∧ x = e"}
HINT = {}

def main():
    W.mkdir(parents=True, exist_ok=True)
    os.chdir(ROOT)
    L = ops()
    wat = HEAD
    for i, (_, name, ps, rs, body) in enumerate(L):
        body = body or " ".join(f"local.get {j}" for j in range(len(ps))) + " " + name
        wat += f'  (func (export "op{i}") {"".join(f"(param {p}) " for p in ps)}{"".join(f"(result {r}) " for r in rs)}{body})\n'
    (W / "s.wat").write_text(wat + ")\n")
    subprocess.run(["wasm-tools", "parse", W / "s.wat", "-o", W / "s.wasm"], check=True)
    subprocess.run(["wasm-tools", "validate", "--features", "all", W / "s.wasm"], check=True)
    out = W / "St"
    subprocess.run(["rm", "-rf", out]); out.mkdir()
    (W / "Gen.lean").write_text('import Jeongbon.Tool.Gen\n#jb_gen "_build/status/s.wasm" St "_build/status/St"\n')
    env = dict(os.environ, CAPMEM_GB=os.environ.get("CAPMEM_GB", "4"))
    r = subprocess.run(["perl", "scripts/cap.pl", "300", "lake", "env", "lean", W / "Gen.lean"], env=env, capture_output=True, text=True)
    print(r.stdout[-400:], end="")
    if r.returncode: print(r.stderr[-400:]); sys.exit(1)
    body = lambda n: "\n".join(l for l in (out / "Fn" / n / "Body.lean").read_text().split("\n") if not l.startswith("import"))
    def proof(n):
        t = (out / "Fn" / n / "Proof.lean").read_text()
        t = "\n".join(l for l in t.split("\n") if not l.startswith("import"))
        t = t.replace("S.FUNCS = fs", "MemS fs m S 65536", 1)
        if n != "h0":
            pre, gh = extra(*L[int(n[2:])])
            if gh: t = re.sub(r"(jb_fn \S+)", r"\1 " + gh, t, count=1)
            if "Fn.h0.no" in "".join(pre): t = t.replace(" may_trap", " may_trap calls h0", 1)
            nm = L[int(n[2:])][1]
            if nm in THROWS: t = re.sub(r"(\n  ensures [^\n]*)", lambda k: k.group(1) + "\n  throws " + THROWS[nm], t, count=1)
            if nm in HINT: t = t.rstrip() + "\n  by " + HINT[nm] + "\n"
            for p in pre: t = t.replace("\n  ensures", " ∧ " + p + "\n  ensures", 1)
        return t
    H0 = body("h0") + "\n".join(l for l in (out / "Fn" / "h0" / "No.lean").read_text().split("\n") if not l.startswith("import")) + proof("h0")
    if len(sys.argv) > 1:
        c = [i for i, o in enumerate(L) if o[1] in sys.argv[1:] or o[0] in sys.argv[1:]]
        if not c: sys.exit("그런 명령이 없다")
        def one(i):
            f = W / f"one{i}.lean"
            f.write_text("import Jeongbon.Tool.Fn\nimport Jeongbon.Tool.Ix\n" + H0 + body(f"op{i}") + proof(f"op{i}"))
            r = subprocess.run(["perl", "scripts/cap.pl", os.environ.get("SECS", "300"), "lake", "env", "lean", f], env=env, capture_output=True, text=True)
            t = "\n".join(l for l in (r.stdout + r.stderr).split("\n") if not re.match(r"^(inst|this)", l)).strip()
            return i, r.returncode, t
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(JOBS) as ex:
            rs = list(ex.map(one, c))
        for i, rc, t in rs: print(("된다 " if rc == 0 and "error" not in t else "안 된다 ") + L[i][1] + ("" if rc == 0 and "error" not in t else "\n" + t[:int(os.environ.get("N", "4000"))]))
        return
    chunks = [list(range(i, min(i + PER, len(L)))) for i in range(0, len(L), PER)]
    marks = {}
    procs, res = [], {}
    def reap(block):
        for p, k, f in procs[:]:
            if block or p.poll() is not None:
                p.wait(); procs.remove((p, k, f)); return True
        return False
    for k, c in enumerate(chunks):
        t = "import Jeongbon.Tool.Fn\nimport Jeongbon.Tool.Ix\n" + H0
        ms = []
        for i in c:
            ms.append((t.count("\n") + 1, i)); t += body(f"op{i}") + proof(f"op{i}")
        marks[k] = ms
        (W / f"c{k}.lean").write_text(t)
    import time
    for k in range(len(chunks)):
        while len(procs) >= JOBS and not reap(False): time.sleep(0.1)
        f = open(W / f"c{k}.txt", "w")
        procs.append((subprocess.Popen(["perl", "scripts/cap.pl", os.environ.get("SECS", "400"), "lake", "env", "lean", W / f"c{k}.lean"], env=env, stdout=f, stderr=f), k, f))
    while procs: reap(True)
    bad = {}
    for k, c in enumerate(chunks):
        text = (W / f"c{k}.txt").read_text(errors="replace")
        for p in re.split(r"(?m)^(?=\S*c\d+\.lean:\d+:\d+: )", text):
            m = re.match(r"\S*c\d+\.lean:(\d+):\d+: error", p)
            if not m:
                if p.startswith("cap:"):
                    for i in c: bad.setdefault(i, ("시간 초과", p.strip()[:100]))
                continue
            i = max((x for x in marks[k] if x[0] <= int(m.group(1))), default=None)
            if i is None: continue
            i = i[1]
            if (r := re.search(r"규칙이 없는 명령 (\S+)", p)): e = ("규칙 없음", r.group(1).split(".", 3)[-1])
            else:
                g = [re.sub(r"\s+", " ", x)[:120] for x in re.findall(r"⊢ (.*(?:\n[ ]+.*)*)", p)]
                g = [x for x in g if not x.startswith("(")] or g
                e = ("남은 목표", g[0] if g else p.split("error: ")[1].split("\n")[0][:120])
            bad.setdefault(i, e)
    cats = collections.OrderedDict()
    for i, (c, name, *_) in enumerate(L): cats.setdefault(c, []).append((name, bad.get(i)))
    ok = len(L) - len(bad)
    o = ["# 지원 현황", "", "`status/run.py`가 만든다. 고치지 않는다. 명령마다 함수 하나를 만들어 증명 엔진이 실제로 끝까지 넘는지를 잰 것이다.",
         "명령을 더하는 방법은 [design.md](design.md) 8.13에 있다. 원자 명령은 `wpe`가 아니라 동시성 층(`tw_*`)이 다루므로 여기에 없다.", "",
         f"**{ok} / {len(L)}**", "", "| 갈래 | 되는 것 |", "|---|---|"]
    for c, xs in cats.items(): o.append(f"| {c} | {sum(1 for x in xs if not x[1])} / {len(xs)} |")
    o += ["", "## 할 일", "", "| 갈래 | 명령 | 까닭 |", "|---|---|---|"]
    for c, xs in cats.items():
        by = collections.OrderedDict()
        for n, b in xs:
            if b: by.setdefault(b, []).append(n)
        for (k, d), ns in by.items():
            o.append(f"| {c} | {', '.join(f'`{n}`' for n in ns)} | {k}: `{d.replace('|', chr(92) + '|')}` |")
    (ROOT / "docs" / "status.md").write_text("\n".join(o) + "\n")
    print(f"되는 명령 {ok}/{len(L)}: docs/status.md")

if __name__ == "__main__": main()
