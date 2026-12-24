#!/usr/bin/env python3
"""둘째 커널 확인: 아직 통과하지 않은 모듈만 nanoda에 보낸다 (design.md 8.14).

사용법: nanoda.py <Ns …>      (LEAN_PATH가 빌드 결과를 가리켜야 한다)
        nanoda.py --all <Ns …>  기록을 쓰지 않고 처음부터 모두

모듈의 열쇠 = SHA-256(도구, 모듈 이름, .olean 내용, import한 모듈들의 열쇠).
그러므로 열쇠가 같으면 그 모듈과 그 아래 전부가 전과 똑같다. 통과한 열쇠는 _build/nanoda/ok에 적는다.
통과한 모듈의 정리는 진술만(axiom으로) 보내고, 정의는 다시 보낸다.
"""
import sys, os, json, hashlib, subprocess, time, glob
from concurrent.futures import ThreadPoolExecutor
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AUDIT = f"{ROOT}/.lake/build/bin/audit"; NANODA = f"{ROOT}/tools/nanoda_lib/target/release/nanoda_bin"
CONF = f"{ROOT}/scripts/nanoda.json"; DIR = f"{ROOT}/_build/nanoda"

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22): h.update(b)
    return h.hexdigest()

def run(check, known, roots):
    p = f"{DIR}/{os.getpid()}"
    try:
        open(p + ".check", "w").write("\n".join(check)); open(p + ".known", "w").write("\n".join(known))
        with open(p + ".exp", "w") as out:
            r = subprocess.run([AUDIT, "export", p + ".check", p + ".known", p + ".used", *roots], stdout=out)
        if r.returncode: return False, "내보내기 실패"
        conf = json.load(open(CONF))
        used = open(p + ".used").read().split("\n")
        conf["permitted_axioms"] += [u for u in used if u]
        json.dump(conf, open(p + ".json", "w"))
        r = subprocess.run([NANODA, p + ".json"], stdin=open(p + ".exp"), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return r.returncode == 0 and "with no errors" in r.stdout, r.stdout.strip()[-2000:]
    finally:
        for f in glob.glob(p + ".*"): os.remove(f)

def main():
    args = sys.argv[1:]; full = "--all" in args; roots = [a for a in args if a != "--all"]
    os.makedirs(DIR, exist_ok=True); okf = f"{DIR}/ok"; t0 = time.time()
    done = set(open(okf).read().split()) if os.path.exists(okf) else set()
    out = subprocess.run([AUDIT, "modules", *roots], stdout=subprocess.PIPE, text=True, check=True).stdout
    mods = [l.split("\t") for l in out.splitlines()]
    tool = "".join(sha(f) for f in (AUDIT, NANODA, CONF))
    files = {m[0]: sorted(glob.glob(glob.escape(m[1]) + "*")) for m in mods}   # .olean, .olean.server, .olean.private
    with ThreadPoolExecutor(8) as ex:
        hs = dict(zip(files, ex.map(lambda fs: "".join(map(sha, fs)), files.values())))
    key = {}
    for name, _, *imps in mods:   # 환경의 모듈 순서는 import가 먼저다
        key[name] = hashlib.sha256("\n".join([tool, name, hs[name], *(key[i] for i in imps)]).encode()).hexdigest()
    check = [m[0] for m in mods if full or key[m[0]] not in done]
    known = [m[0] for m in mods if m[0] not in set(check)]
    if not check:
        print(f"모듈 {len(mods)}개 모두 전에 확인한 그대로다 ({time.time()-t0:.0f}초)"); return 0
    good, msg = run(check, known, roots)
    if not good and known:   # 진술만으로는 모자랄 때(증명 항을 펼치는 계산)는 처음부터 모두 본다
        print(f"다시 모두 확인한다: {msg[-300:]}"); check, known = [m[0] for m in mods], []
        good, msg = run(check, known, roots)
    if not good: print(msg); return 1
    with open(okf, "a") as f: f.write("".join(key[m] + "\n" for m in check))
    print(f"{msg.splitlines()[-1]} (모듈 {len(check)}/{len(mods)}개 확인, 나머지는 전에 확인, {time.time()-t0:.0f}초)")
    return 0
sys.exit(main())
