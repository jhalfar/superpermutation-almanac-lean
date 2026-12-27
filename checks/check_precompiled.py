"""Every finite check of this package is evaluated by the kernel: fail if a Lean file uses native_decide or reduceBool."""
import pathlib
import re
import sys

P = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent


def code(t):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", t, flags=re.S))


bad = [str(f.relative_to(P)) for f in P.rglob("*.lean") if ".lake" not in f.relative_to(P).parts
       and re.search(r"native_decide|ofReduceBool|reduceBool", code(f.read_text(encoding="utf-8")))]
print("FAIL: " + " ".join(bad) if bad else "no native_decide")
sys.exit(bool(bad))
