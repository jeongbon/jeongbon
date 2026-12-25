#!/usr/bin/env python3
"""명세의 빌드 지시(`Build`)를 그대로 따르고, 증명된 라이브러리를 해시로 주고받는다 (design.md 8.14).

  lib.py sync <프로젝트> <build.json>      명세의 deps 중 해시가 있는 것을 받아 Libs/<이름>/에 놓고 lakefile.toml에 적는다
  lib.py stage <프로젝트> <build.json>     명세에 적힌 파일만 담은 폴더(target/spec)를 만든다. 빌드는 그 안에서만 한다
  lib.py unlock <프로젝트>                 Libs가 아직 없을 때 명세만은 지을 수 있게 lakefile.toml의 라이브러리 칸을 비운다
  lib.py check <프로젝트> <cap.pl>          놓인 라이브러리의 증명이 그대로 쓰이는지 보고, 처음 보는 것은 커널에 한 번 다시 보인다
  lib.py publish <프로젝트> <build.json> <파일.wasm>   꾸러미를 만들어 레지스트리에 넣고 해시를 낸다 (scripts/publish.sh가 검증 뒤에 부른다)

꾸러미 = <해시>.tar.gz 하나. 이름이 곧 내용의 SHA-256이라 어디서 받든 확인할 수 있다.
담는 것: 소스, 명세, 증명(.lean), 커널이 확인한 결과(.olean), WASM, 명세 해시(spec.lock), 만든 정본의 버전.
레지스트리: $JB_REGISTRY (폴더나 http(s) 주소. 기본 ~/.jeongbon/registry). 거기 없으면 저장소의 registry/에서 찾는다
"""
from concurrent.futures import ThreadPoolExecutor
import gzip, hashlib, io, json, os, re, shutil, sys, tarfile, tomllib, urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REG = os.environ.get("JB_REGISTRY") or str(Path.home() / ".jeongbon/registry")
BEGIN, END = "# --- 명세의 deps (scripts/lib.py가 쓴다) ---", "# --- 끝 ---"


def die(m):
    print(f"error: {m}", file=sys.stderr); sys.exit(1)


def write(p, data):
    p.parent.mkdir(parents=True, exist_ok=True)
    if not (p.is_file() and p.read_bytes() == data): p.write_bytes(data)


def toolchain():
    """꾸러미의 .olean이 맞으려면 같아야 하는 것: Lean 버전과 정본의 Lean 원본"""
    h = hashlib.sha256((ROOT / "lean-toolchain").read_bytes())
    for f in sorted((ROOT / "Jeongbon").rglob("*.lean")):
        h.update(str(f.relative_to(ROOT)).encode()); h.update(f.read_bytes())
    return h.hexdigest()


def safe(name):
    if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", name) or ".." in name: die(f"쓸 수 없는 이름: {name}")
    return name


def rel(f):
    if not f or f.startswith("/") or "\\" in f or any(x in ("", ".", "..") for x in f.split("/")):
        die(f"명세 files의 경로는 프로젝트 안이어야 한다: {f}")
    if f.split("/")[0] in ("Libs", "target", ".lake"): die(f"만들어지는 폴더는 files에 적지 않는다: {f}")
    return f


# ---------- lakefile의 라이브러리 칸 ----------

def block(proj, names):
    p = proj / "lakefile.toml"; s = p.read_text()
    s = re.sub(rf"\n*{re.escape(BEGIN)}.*?{re.escape(END)}\n?", "\n", s, flags=re.S)
    if names:
        s = s.rstrip("\n") + f"\n\n{BEGIN}\n" + "".join(f'[[require]]\nname = "{n}"\npath = "Libs/{n}"\n' for n in names) + f"{END}\n"
    if s != p.read_text(): p.write_text(s)


def unlock(proj):
    s = (proj / "lakefile.toml").read_text()
    if any(not (proj / x / "lakefile.toml").is_file() for x in re.findall(r'^path = "(Libs/[^"]+)"', s, re.M)): block(proj, [])


# ---------- 가져오기 ----------

def fetch(h):
    if not re.fullmatch(r"[0-9a-f]{64}", h): die(f"해시가 아니다: {h}")
    cache = Path.home() / ".jeongbon/cache" / f"{h}.tar.gz"
    if not (cache.is_file() and hashlib.sha256(cache.read_bytes()).hexdigest() == h):
        src = f"{REG.rstrip('/')}/{h}.tar.gz"
        try:
            data = urllib.request.urlopen(src).read() if re.match(r"https?://", src) else Path(src).read_bytes()
        except OSError as e:
            near = ROOT / "registry" / f"{h}.tar.gz"   # 저장소에 함께 실린 꾸러미
            if not near.is_file(): die(f"라이브러리를 받지 못했다: {src} ({e})")
            data = near.read_bytes()
        if hashlib.sha256(data).hexdigest() != h: die(f"라이브러리의 내용이 명세의 해시와 다르다: {src}")
        cache.parent.mkdir(parents=True, exist_ok=True)
        tmp = cache.with_suffix(f".{os.getpid()}"); tmp.write_bytes(data); tmp.replace(cache)
    return cache


def sync(proj, spec):
    deps = [d for d in spec["deps"] if d["hash"]]; libs = proj / "Libs"; tc = toolchain()
    for d in deps:
        n = safe(d["name"]); dst = libs / n
        if not ((dst / "hash").is_file() and (dst / "hash").read_text().strip() == d["hash"]):
            shutil.rmtree(dst, ignore_errors=True); dst.mkdir(parents=True)
            with tarfile.open(fetch(d["hash"])) as t: t.extractall(dst, filter="data")
            (dst / "hash").write_text(d["hash"] + "\n")
            print(f"라이브러리 {n}: {d['hash'][:12]}… 놓음")
        else:   # 놓인 뒤 바뀐 소스는 꾸러미의 것으로 되돌린다 (.olean은 check가 내용의 해시로 본다)
            with tarfile.open(fetch(d["hash"])) as t:
                for i in t:
                    if i.isfile() and not i.name.startswith(".lake/"):
                        b = t.extractfile(i).read(); f = dst / i.name
                        if not (f.is_file() and f.read_bytes() == b): write(f, b); print(f"라이브러리 {n}: 꾸러미와 다른 {i.name}을 되돌림")
        meta = json.loads((dst / "jeongbon.json").read_text())
        if meta["name"] != n or meta["version"] != d["version"]:
            die(f"라이브러리 {n} {d['version']}의 해시가 가리키는 것은 {meta['name']} {meta['version']}이다")
        if meta["toolchain"] != tc: print(f"라이브러리 {n}: 만든 정본의 버전이 달라, 실린 증명을 지금 정본으로 한 번 다시 짓는다")
        # 라이브러리가 쓰는 라이브러리도 명세에 드러나야 한다
        for e in meta["deps"]:
            if e["hash"] and not any(x["name"] == e["name"] and x["hash"] == e["hash"] for x in deps):
                die(f"라이브러리 {n}이 쓰는 {e['name']}(해시 {e['hash']})을 명세의 deps에 적어야 한다")
    if libs.is_dir():
        for x in libs.iterdir():
            if x.name not in {d["name"] for d in deps}: shutil.rmtree(x)
    block(proj, [d["name"] for d in deps]); manifest(proj, deps)


def manifest(proj, deps):
    """lake의 꾸러미 목록(lake-manifest.json)이 놓인 라이브러리를 알게 한다. 모두 폴더라 내려받는 것이 없다"""
    import subprocess
    p = proj / "lake-manifest.json"
    got = {x["name"] for x in json.loads(p.read_text())["packages"]} if p.is_file() else set()
    for d in deps:
        if d["name"] not in got and subprocess.run(["lake", "update", d["name"]], cwd=proj, stdout=sys.stderr).returncode:
            die(f"lake가 라이브러리 {d['name']}을 받아들이지 않는다")


def check(proj, cap):
    """실려 온 증명을 확인한다. 다시 짓지 않고(lake의 기록이 맞으면), 처음 보는 .olean은 커널에 한 번 다시 보인다."""
    import subprocess, time
    okf = Path.home() / ".jeongbon/checked"; ok = set(okf.read_text().split()) if okf.is_file() else set()
    for dst in sorted((proj / "Libs").iterdir()):
        ns = json.loads((dst / "jeongbon.json").read_text())["ns"]; h = (dst / "hash").read_text().strip(); t0 = time.time()
        r = subprocess.run(["lake", "build", "--no-build", f"{dst.name}/{ns}"], cwd=proj, capture_output=True, text=True)
        if r.returncode:
            print(f"라이브러리 {dst.name}: 만든 정본이 달라 다시 짓는다")
            if subprocess.run([cap, "3600", "lake", "build", f"{dst.name}/{ns}"], cwd=proj).returncode: die(f"라이브러리 {dst.name}을 지금 정본으로 짓지 못했다")
        else: print(f"라이브러리 {dst.name}: 실려 온 증명 그대로 ({time.time()-t0:.1f}초)")
        olean = dst / ".lake/build/lib/lean"; fs = sorted(olean.rglob("*.olean"))
        k = hashlib.sha256("".join([h, toolchain(), *(hashlib.sha256(f.read_bytes()).hexdigest() for f in fs)]).encode()).hexdigest()
        if k in ok: continue
        t0 = time.time(); mods = [".".join(f.relative_to(olean).with_suffix("").parts) for f in fs]
        # 모듈마다 따로: 이름을 주면 그 아래 모듈까지 한꺼번에 돌다 죽는다. 그래서 하위 모듈이 있는 이름(import만 있는 뿌리)은
        # 여기서 빼고, 쓰는 쪽이 그것을 import하면 nanoda가 본다 (nanoda는 최종 정리가 닿는 모듈을 모두 본다).
        own = [m for m in mods if not any(x.startswith(m + ".") for x in mods)]
        one = lambda m: (m, subprocess.run([cap, "1800", "lake", "env", "leanchecker", m], cwd=proj, capture_output=True, text=True))
        with ThreadPoolExecutor(4) as ex:
            for m, r in ex.map(one, own):
                if r.returncode: die(f"라이브러리 {dst.name}의 {m}: 커널 확인을 통과하지 못했다 (끝난 값 {r.returncode})\n{(r.stdout + r.stderr)[-800:]}")
        mods = own
        okf.parent.mkdir(parents=True, exist_ok=True)
        with open(okf, "a") as f: f.write(k + "\n")
        print(f"라이브러리 {dst.name}: 커널로 모듈 {len(mods)}개 확인 ({time.time()-t0:.1f}초, 이 꾸러미는 이번 한 번뿐)")


# ---------- 명세에 적힌 파일만으로 짓기 ----------

def stage(proj, spec):
    files = [rel(f) for f in spec["files"]]
    if not files: die("명세의 files가 비어 있다: 빌드할 파일을 모두 적는다")
    out = proj / "target/spec"; keep = set()
    for f in files:
        if not (proj / f).is_file(): die(f"명세의 files에 적힌 파일이 없다: {f}")
        write(out / f, (proj / f).read_bytes()); keep.add(out / f)
        (out / f).chmod(0o755 if (proj / f).stat().st_mode & 0o100 else 0o644)  # 실행하는 파일(링커 따위)은 그대로 실행할 수 있게
    for d in spec["deps"]:
        if not d["hash"]: continue
        base = proj / "Libs" / safe(d["name"])
        for f in json.loads((base / "jeongbon.json").read_text())["files"]:
            t = out / "Libs" / d["name"] / rel(f); write(t, (base / f).read_bytes()); keep.add(t)
    for p in sorted(out.rglob("*"), reverse=True):
        if "zzz_export" in p.relative_to(out).parts: continue
        if p.is_file() and p not in keep: p.unlink()
        elif p.is_dir() and not any(p.iterdir()): p.rmdir()
    if spec["lang"] == "rust": rust(out, spec)
    extra = sorted(str(p.relative_to(proj)) for p in (proj / "src").rglob("*") if p.is_file() and str(p.relative_to(proj)) not in files)
    if extra: print(f"알림: 명세에 없어 빌드에 넣지 않은 파일: {', '.join(extra)}", file=sys.stderr)
    print(out)


def rust(out, spec):
    """Cargo.lock에 있는 꾸러미 = 명세의 deps (이름과 버전, 간접 의존성까지)"""
    for f in ("Cargo.toml", "Cargo.lock"):
        if f not in spec["files"]: die(f"명세의 files에 {f}가 없다")
    toml = tomllib.loads((out / "Cargo.toml").read_text())
    me = toml["package"]["name"]
    lock = tomllib.loads((out / "Cargo.lock").read_text())
    got = {(p["name"], p["version"]) for p in lock.get("package", []) if p["name"] != me}
    want = {(d["name"], d["version"]) for d in spec["deps"]}
    if got - want: die("Cargo.lock에 있으나 명세의 deps에 없는 의존성: " + ", ".join(" ".join(x) for x in sorted(got - want)))
    if want - got: die("명세의 deps에 있으나 Cargo.lock에 없는 의존성: " + ", ".join(" ".join(x) for x in sorted(want - got)))
    src = {p["name"]: p.get("source", "") for p in lock.get("package", [])}
    for d in spec["deps"]:
        if d["hash"] and src[d["name"]]: die(f"{d['name']}은 해시로 고정한 라이브러리인데 Cargo가 다른 곳에서 받는다: {src[d['name']]}")
        if not d["hash"] and not src[d["name"]].startswith("registry+"): die(f"{d['name']}의 출처가 레지스트리가 아니다 (증명된 라이브러리면 hash를 적는다)")


    if {"lib", "rlib"} & set(toml.get("lib", {}).get("crate-type", [])):   # 끼워 쓰이는 라이브러리의 껍데기 (rust.sh)
        w = out / "zzz_export"; prof = re.findall(r"^\[profile\..*?(?=^\[(?!profile\.)|\Z)", (out / "Cargo.toml").read_text(), re.S | re.M)
        write(w / "Cargo.toml", (f'[package]\nname = "zzz_export"\nversion = "0.0.0"\nedition = "2021"\n\n[lib]\ncrate-type = ["cdylib"]\n\n'
              f'[dependencies]\n{me} = {{ path = ".." }}\n\n[workspace]\n\n' + "".join(prof)).encode())
        write(w / "src/lib.rs", f"#![no_std]\nextern crate {me.replace('-', '_')};\n".encode())
        write(w / "Cargo.lock", ((out / "Cargo.lock").read_text().rstrip("\n") +
              f'\n\n[[package]]\nname = "zzz_export"\nversion = "0.0.0"\ndependencies = [\n "{me}",\n]\n').encode())


# ---------- 내놓기 ----------

def publish(proj, spec, wasm):
    ns = re.search(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"', (proj / "lakefile.toml").read_text()).group(1)
    name = proj.name; version = "0"
    if spec["lang"] == "rust":
        pk = tomllib.loads((proj / "Cargo.toml").read_text())["package"]; name, version = pk["name"], pk["version"]
    lake = tomllib.loads((proj / "lakefile.toml").read_text())["name"]
    if lake != name: die(f"lakefile.toml의 이름({lake})이 꾸러미 이름({name})과 다르다")
    names = set(spec["files"]) | {"lakefile.toml", "lean-toolchain", "spec.lock", f"{ns}.lean"}
    for d in (proj / ns, proj / ".lake/build/lib/lean" / ns, proj / ".lake/build/ir" / ns):
        names |= {str(f.relative_to(proj)) for f in d.rglob("*") if f.is_file()}
    for d in (".lake/build/lib/lean", ".lake/build/ir"):   # 기록(.trace)까지 실어야 lake가 다시 짓지 않는다
        names |= {str(f.relative_to(proj)) for f in (proj / d).glob(f"{ns}.*") if f.is_file()}
    meta = dict(name=name, version=version, ns=ns, lang=spec["lang"], langVersion=spec["version"], files=spec["files"],
                deps=spec["deps"], toolchain=toolchain(), wasm=hashlib.sha256(Path(wasm).read_bytes()).hexdigest())
    items = {n: (proj / n).read_bytes() for n in names}
    items["jeongbon.json"] = json.dumps(meta, ensure_ascii=False, indent=1, sort_keys=True).encode()
    items["module.wasm"] = Path(wasm).read_bytes()
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.PAX_FORMAT) as t:   # 순서·시각·주인을 지워 같은 내용이면 같은 해시
        for n in sorted(items):
            i = tarfile.TarInfo(n); i.size = len(items[n]); i.mode = 0o644; t.addfile(i, io.BytesIO(items[n]))
    data = gzip.compress(raw.getvalue(), 6, mtime=0); h = hashlib.sha256(data).hexdigest()
    if re.match(r"https?://", REG): die("http 레지스트리에는 파일을 직접 올린다: JB_REGISTRY를 폴더로 둔다")
    write(Path(REG) / f"{h}.tar.gz", data)
    print(f'{{ name := "{name}", version := "{version}", hash := "{h}" }}')


def main():
    a = sys.argv[1:]
    if len(a) == 2 and a[0] == "unlock": return unlock(Path(a[1]))
    if len(a) == 3 and a[0] == "check": return check(Path(a[1]).resolve(), a[2])
    if len(a) < 3 or a[0] not in ("sync", "stage", "publish"): print(__doc__, file=sys.stderr); sys.exit(2)
    proj = Path(a[1]).resolve(); spec = json.loads(Path(a[2]).read_text())
    {"sync": sync, "stage": stage, "publish": publish}[a[0]](proj, spec, *a[3:])


main()
