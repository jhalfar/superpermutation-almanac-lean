#!/usr/bin/env python3
"""Fail when a finite check would run in the interpreter.

    python3 checks/check_precompiled.py [PACKAGE_DIR [EXCEPTIONS]]

A theorem proved by native_decide is fast only if the definitions it evaluates lie in a module that lake compiles to a
shared library, that is, in the roots of a lean_lib with precompileModules = true. This script reads the sources only.
From the statements proved by native_decide it follows every name to the definitions of that name in the imported
modules of the package, and lists each module that is reached but is not among the precompiled roots.
Names are compared by their last component, so the result can contain too much. An instance counts as
reached when its type names a proposition that is reached.
The exceptions are in precompiled_allow.tsv next to this script or, for another package, in the file given as the second
argument: module, names (* for a small audit that may run in the interpreter), reason. I looked at them one by one.
"""
import collections, re, sys, tomllib
from pathlib import Path

ALLOWED, SMALL = {}, set()
exc = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).resolve().parent / "precompiled_allow.tsv"
for l in exc.read_text(encoding="utf-8").splitlines() if exc.exists() else ():
    if l.strip() and not l.startswith("#"):
        mod, used, reason = l.split("\t")
        if not reason.strip():
            sys.exit(f"{exc}: {mod} has no reason")
        if used == "*":
            SMALL.add(mod)
        else:
            ALLOWED[mod] = set(used.split())
pkg = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent)
MOD = r"(?:private |protected |noncomputable |unsafe |partial |nonrec )*"
HEAD = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*" + MOD +
                  r"(def|abbrev|instance|theorem|lemma|structure|inductive|class|example|opaque|axiom|namespace|section|end|open|"
                  r"variable|universe|set_option|attribute|local|scoped|macro|syntax|notation|#\w+)\b\s*([^\s:({\[]*)")
TOKEN = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")


def clean(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "/-":
            depth += 1; i += 2
        elif two == "-/" and depth:
            depth -= 1; i += 2
        elif two == "--" and not depth:
            i = s.find("\n", i)
            if i < 0:
                break
        else:
            if not depth or s[i] == "\n":
                out.append(s[i])
            i += 1
    return "".join(out)


def names(text):
    """every component, because M.f, f and x.f can all mean the definition f"""
    return {c for t in TOKEN.findall(text) for c in t.split(".")}


mods = {}
for p in pkg.rglob("*.lean"):
    if ".lake" not in p.relative_to(pkg).parts:
        mods[".".join(p.relative_to(pkg).with_suffix("").parts)] = clean(p.read_text(encoding="utf-8-sig"))
deps = {m: [d for d in re.findall(r"^\s*(?:public )?import\s+(\S+)", s, re.M) if d in mods] for m, s in mods.items()}
roots = set()
for lib in tomllib.loads((pkg / "lakefile.toml").read_text(encoding="utf-8")).get("lean_lib", []):
    if lib.get("precompileModules"):
        roots |= set(lib.get("roots", [lib["name"]]))
if not roots or roots - set(mods):
    sys.exit(f"no precompiled roots, or roots without a source: {sorted(roots - set(mods))}")

defs = {}      # module -> [(name, names used)] for definitions that leave code
starts = {}    # module -> names in statements proved by native_decide
for m, s in mods.items():
    lines, blocks = s.split("\n"), []
    for l in lines:
        h = HEAD.match(l)
        if h:
            blocks.append([h[1], h[2], [l]])
        elif blocks:
            blocks[-1][2].append(l)
    defs[m], starts[m] = [], set()
    for kind, name, body in blocks:
        text = "\n".join(body)
        if kind in ("def", "abbrev", "instance", "opaque"):
            sig = text.split(":=", 1)[0]
            if re.search(r":\s*(Prop|Type\S*|Sort\S*)\s*$", sig.strip()):
                kind = "prop"                 # a proposition or a type: no code, but followed, it is unfolded
            defs[m].append((name.split(".")[-1], names(text), kind, names(sig)))
        if re.search(r"\bnative_decide\b", text):
            starts[m] |= names(text)


def closure(m):
    seen, todo = {m}, [m]
    while todo:
        for d in deps[todo.pop()]:
            if d not in seen:
                seen.add(d); todo.append(d)
    return seen


props = {n for ds in defs.values() for n, _, kind, _ in ds if kind == "prop"}
memo, bad = {}, collections.defaultdict(lambda: [0, set(), set()])
evals = [m for m in mods if starts[m] and m not in SMALL]
for m in evals:
    key = (tuple(sorted(deps[m])), frozenset(starts[m]), tuple(x[0] for x in defs[m]))
    if key not in memo:
        table = collections.defaultdict(list)
        for d in closure(m):
            for n, used, kind, sig in defs[d]:
                table[n].append((d, used, kind))
                if kind == "instance":        # used without being named, through the proposition in its type
                    for q in sig & props:
                        table[q].append((d, used, n or "instance"))
        reached, seen, todo = collections.defaultdict(set), set(), list(starts[m])
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            seen.add(n)
            for d, used, kind in table.get(n, ()):
                if kind != "prop":
                    reached[d].add(n)
                todo.extend(used - seen)
        memo[key] = reached
    for d, ns in memo[key].items():
        if d != m and d not in roots:
            b = bad[d]; b[0] += 1; b[1] |= ns; b[2] |= {m} if len(b[2]) < 2 else set()
fail = {d: [n, ns - ALLOWED.get(d, set()), ex] for d, (n, ns, ex) in bad.items() if ns - ALLOWED.get(d, set())}
print(f"{len(evals)} evaluation modules and {len(SMALL)} small audits, {len(roots)} precompiled roots, {len(fail)} definition modules outside them, "
      f"{len(bad) - len(fail)} allowed")
for d, (n, ns, ex) in sorted(fail.items(), key=lambda x: -x[1][0]):
    print(f"  {d}: reached from {n} modules, e.g. {sorted(ex)}, through {sorted(ns)}")
unused = sorted(f"{d}.{n}" for d, ns in ALLOWED.items() for n in ns - (bad[d][1] if d in bad else set()))
if unused:
    print("  exceptions no longer needed:", unused)
sys.exit(1 if fail or unused or not evals else 0)
