#!/usr/bin/env python3
"""verify.sh의 기록에서 실패한 자리를 할 일 목록으로 모은다: worklist.py <기록 폴더> <낼 파일>

갈래마다 무엇을 더하면 되는지가 정해져 있다 (docs/design.md §8.13)."""
import pathlib, re, sys

KINDS = [
    (r"규칙이 없는 명령 (\S+)", "없는 규칙", "명령의 `wp_*_e` 규칙을 쓰고 `wpe_dispatch`에 한 줄 더한다"),
    (r"힌트 요청: (루프 \S+)", "루프 불변식", "그 함수의 `Proof.lean`에 `jb_loop`를 적는다"),
    (r"맞는 계약 가정이 없음", "없는 계약", "부르는 함수의 계약(`jb_fn` 또는 `jb_lib`)을 채운다"),
    (r"의 계약\(\S+\)이 없다", "없는 계약", "export 함수의 계약(`jb_fn`)을 채운다"),
    (r"jb_piece|jb_boot", "명세와의 연결", "표현 함수의 고쳐쓰기를 `@[jb_norm]`으로 더하거나 `<export>_ok`를 적는다"),
    (r"jb_export", "명세와의 연결", "계약의 꼴을 명세에 맞추거나 `<export>_ok`를 적는다"),
    (r"unsolved goals", "못 닫은 목표", "계약·불변식을 고치거나 `wpe_fin_hook`에 풀이를 더한다"),
    (r"초과로 끝냄", "시간·메모리 초과", "불변식 힌트를 적거나 전술의 느린 자리를 고친다"),
]

def main():
    logs, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    rows = []
    for f in sorted(logs.glob("*.log")):
        name = f.name[:-4]
        if name in ("nanoda", "tools") or name.endswith(".audit") or (logs / f"{name}.ok").exists():
            continue
        text = f.read_text(errors="replace")
        # 메시지 단위: `error: 파일:줄:칸: …`부터 다음 메시지까지
        parts = re.split(r"(?m)^(?=(?:error|warning|info|trace|cap): |[✔✖⚠ℹ] )", text)
        seen = 0
        for p in parts:
            if not (p.startswith("error: ") or p.startswith("cap: ")):
                continue
            m = re.match(r"error: (\S+?\.lean:\d+):\d+: ", p)
            if p.startswith("error: ") and not m and "error: build failed" in p:
                continue
            where = m.group(1) if m else ""
            kind, todo, what = "기타", "기록을 본다", p.split("\n")[0][:140]
            for rx, k, t in KINDS:
                if (h := re.search(rx, p)):
                    kind, todo = k, t
                    what = h.group(1) if h.groups() else what
                    break
            goal = re.search(r"⊢ (.*(?:\n[ ]+.*)*)", p)
            g = re.sub(r"\s+", " ", goal.group(1))[:160] if goal else ""
            rows.append((name, kind, where, what.replace("|", "\\|"), g.replace("|", "\\|"), todo)); seen += 1
        if not seen:
            last = text.strip().split("\n")[-1][:140] if text.strip() else "기록이 비었다"
            rows.append((name, "기타", "", last.replace("|", "\\|"), "", "기록을 본다"))
    for f in sorted(logs.glob("*.audit.log")):
        if (m := re.search(r"감사 실패: (.*)", f.read_text(errors="replace"))):
            rows.append((f.name[:-10], "감사", "", m.group(1)[:140].replace("|", "\\|"), "",
                         "신뢰 대상을 일부러 고쳤으면 `audit record`로 다시 기록하고, 아니면 바뀐 곳을 되돌린다"))
    rows = list(dict.fromkeys(rows))
    with out.open("w") as w:
        w.write("# 할 일 (scripts/verify.sh가 만든다)\n\n")
        if not rows:
            w.write("없음\n"); return
        w.write("| 프로젝트 | 갈래 | 자리 | 무엇 | 남은 목표 | 할 일 |\n|---|---|---|---|---|---|\n")
        for r in rows:
            w.write("| " + " | ".join(x if i != 4 or not x else f"`{x}`" for i, x in enumerate(r)) + " |\n")
    print(f"  할 일 {len(rows)}개: {out}")

main()
