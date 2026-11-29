# Compare the bodies of all theorem-like environments between two directories of .tex files.
import re, sys, os
ORDER = ["sec_intro","sec_prelim","sec_patterns","sec_roots","sec_hecke","sec_l5","sec_l3a","sec_l3b",
         "sec_l2a","sec_l2b","sec_l2c","sec_l2d","sec_j1","sec_j1pp","sec_final"]
ENV = r"(theorem|lemma|proposition|corollary|definition|theoremA|theoremB|theoremBp|theoremC)"
pat = re.compile(r"\\begin\{" + ENV + r"\}(.*?)\\end\{\1\}", re.S)
def blocks(d):
    out = []
    for f in ORDER:
        txt = open(os.path.join(d, f + ".tex"), encoding="utf-8").read()
        for m in pat.finditer(txt):
            out.append((f, m.group(1), " ".join(m.group(2).split())))
    return out
a = blocks(sys.argv[1]); b = blocks(sys.argv[2])
print("statements v1:", len(a), "v2:", len(b))
if len(a) != len(b):
    print("FAIL: different number of statements"); sys.exit(1)
nd = 0
for (fa, ea, ta), (fb, eb, tb) in zip(a, b):
    if (fa, ea) != (fb, eb):
        print("FAIL: environment sequence differs", fa, ea, fb, eb); sys.exit(1)
    if ta != tb:
        nd += 1
        lab = re.search(r"\\label\{([^}]*)\}", tb)
        print("CHANGED:", fb, eb, lab.group(1) if lab else "(no label)")
print("changed statements:", nd)
