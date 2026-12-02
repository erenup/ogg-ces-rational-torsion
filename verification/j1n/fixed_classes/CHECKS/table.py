#!/usr/bin/env python3
"""Prints the table of STATEMENT.md from a transcript of hyp2.py (argument 1). Standard library only."""
import re
import sys


def fail(message):
    print("REFUSED: " + message)
    sys.exit(1)


if len(sys.argv) != 2:
    fail("usage: table.py TRANSCRIPT")
rows = []
for line in open(sys.argv[1], encoding="utf-8"):
    if line.startswith("STATUS="):
        if line.strip() != "STATUS=ALL_HOLD":
            fail("the transcript does not end with ALL_HOLD")
        continue
    m = re.match(r"p=(\d+) rank=(\d+) S=([\d,]+) kernel_order=4 conjugation_moves_kernel=yes .*"
                 r"witness\(-1\)=(\d+) witness\(-2\)=(\d+) witness\(-2p\)=(\d+) control\(-p\)=(\S+) HYPOTHESIS_H=HOLDS$",
                 line.strip())
    if not m:
        fail("a line that is not a row with the hypothesis holding")
    if "DOES_NOT_KILL" in m.group(7):
        fail("consistency row fails")
    rows.append(m.groups())
print("| p | genus of X_0(2p) | S | r for d = -1 | r for d = -2 | r for d = -2p |")
print("|---:|---:|---|---:|---:|---:|")
for p, rank, S, r1, r2, r3, control in rows:
    print("| %s | %d | %s | %s | %s | %s |" % (p, int(rank) // 2, S.replace(",", ", "), r1, r2, r3))
print("rows: %d; largest prime in any S: %d; largest r: %d"
      % (len(rows), max(int(x) for row in rows for x in row[2].split(",")),
         max(int(x) for row in rows for x in row[3:6])))
