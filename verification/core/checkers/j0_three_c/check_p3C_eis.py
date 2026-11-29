#!/usr/bin/env python3
"""Exact consequence test of Theorem C (proofs/THREE_BRANCH_C.md) by the plus Eisenstein kernel.

For a level N the group J_0(N)(Q)[3^infty] is contained in
    E+(N) = (H_1(X_0(N), Z_(3))^+ ⊗ Q_3/Z_3)[T_l - l - 1 : l in S]
(S a finite set of primes not dividing 3N; see the header of eisplus_elliptic.py, a patched copy of the reference
module in which Manin symbols fixed by R are set to 0, so that elliptic points of order 3 are allowed).
The checker computes E+(N) exactly and compares it with C(N)[3^infty] (from eta quotients):
 - it FAILS if ord_3 #C(N) > ord_3 #E+(N) (contradiction with C(N) ⊆ J_0(N)(Q)_tors ⊆ E+);
 - if the orders agree, J_0(N)(Q)[3^infty] = C(N)[3^infty] is proved for this N by the computation alone
   ("CONFIRMED"), and the invariants must agree;
 - otherwise nothing is concluded ("inconclusive").
Validation of the patch (levels with elliptic points of order 3 and known answer, Mazur's theorem for prime
level): N = 19, 37 (Z/3), 73 (Z/3), 109 (Z/9), 163 (Z/27), 7, 13 (trivial, genus 0), 31, 43, 61, 67 (trivial).
Negative controls: with T_l - l in place of T_l - l - 1 the kernel is trivial at N = 19; a lower bound
inflated by one factor 3 (planted through run()) is reported as a contradiction at N = 19, 57, 219.
The minus kernel E- (classes on which complex conjugation acts by -1) is printed as well; where it agrees
with E+ the result does not depend on the sign convention for complex conjugation.
C(N) is computed by verification/core/checkers/j0_three_c/refs/shared/check_cuspidal.py as (rational cuspidal divisors of degree 0) modulo
(divisors of eta quotients satisfying Ligozat's conditions); this is the true C(N) because every rational
modular unit is a constant times an eta quotient (proofs/THREE_BRANCH_D.md, Remark 5.1; Yoo, arXiv 1908.06411,
Thm 3.6) and Ligozat's conditions are necessary and sufficient.
Usage: python3 -I -O check_p3C_eis.py [NMAX]   (default 400): levels N = 3M <= NMAX and N = M <= NMAX/3,
M > 1 a product of primes = 1 mod 3.
"""
import sys, os, importlib.util


def fail(msg):
    print("FAIL:", msg)
    print("RESULT: FAIL")
    sys.exit(1)


HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("eisplus_elliptic", os.path.join(HERE, "eisplus_elliptic.py"))
if spec is None or spec.loader is None:
    fail("cannot load eisplus_elliptic.py")
ep = importlib.util.module_from_spec(spec)
_argv = sys.argv
sys.argv = [_argv[0]]
spec.loader.exec_module(ep)
sys.argv = _argv
pc, cusp = ep.pc, ep.cusp


def in_class(M):
    return M > 1 and all(q % 3 == 1 for q in cusp.factor(M))


def run(N, K=8, plant=0):
    """Returns (cpart, ev, used, nfix, verdict, em): exponents of C(N)[3^inf] and of E+(N), the number of
    primes used, the number of R-fixed symbols, verdict in {"confirmed", "inconclusive", "contradiction"},
    and the exponents of the minus kernel E-(N).  plant > 0 inflates the lower bound ord_3 #C(N) by plant
    (used only for the negative control)."""
    inv = cusp.cuspidal_group(N)
    cpart = sorted(ep.vp(x, 3) for x in inv if x % 3 == 0)
    low = sum(cpart) + plant
    g = pc.genus_and_cusps(N)[0]
    if g == 0:
        return cpart, [], 0, 0, ("contradiction" if low else "confirmed"), []
    M = ep.Module(N, 3, K)
    used = 6
    ev = M.kernel_invariants(ep.primes_for(N, 3, used))
    if sum(ev) > low:
        used = 12
        ev = M.kernel_invariants(ep.primes_for(N, 3, used))
    em = M.kernel_invariants(ep.primes_for(N, 3, used), sgn=-1)
    if low > sum(ev):
        verdict = "contradiction"
    elif low == sum(ev):
        verdict = "confirmed" if (plant or cpart == ev) else "contradiction"
    else:
        verdict = "inconclusive"
    return cpart, ev, used, len(M.rfixed), verdict, em


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    known = {19: [1], 37: [1], 73: [1], 109: [2], 163: [3], 7: [], 13: [], 31: [], 43: [], 61: [], 67: []}
    for N in sorted(known):
        cpart, ev, used, nfix, verdict, em = run(N)
        if verdict != "confirmed" or cpart != known[N] or (pc.genus_and_cusps(N)[0] > 0 and ev != known[N]):
            fail("validation at prime level %d: C=%s E+=%s, Mazur gives %s" % (N, cpart, ev, known[N]))
        if pc.genus_and_cusps(N)[0] > 0 and nfix != 2:
            fail("validation: expected 2 symbols fixed by R at prime level %d" % N)
    print("validation: prime levels %s (elliptic points of order 3 present) agree with Mazur's theorem" % sorted(known))
    M19 = ep.Module(19, 3, 8)
    if M19.kernel_invariants(ep.primes_for(19, 3, 6), shift=0) != []:
        fail("negative control: T_l - l should give the trivial group at N = 19")
    # planted failures through run(): an inflated lower bound must be reported as a contradiction
    for N in (19, 57, 219):
        if run(N, plant=1)[4] != "contradiction":
            fail("negative control: a lower bound inflated by one factor 3 was not detected at N = %d" % N)
    print("negative controls passed (T_l - l at N = 19; planted inflation of ord_3 #C(N) at N = 19, 57, 219)")
    conf, inc = [], []
    minus_differs = []
    levels = sorted([3 * M for M in range(2, nmax // 3 + 1) if in_class(M)] + [M for M in range(2, nmax // 3 + 1) if in_class(M)])
    for N in levels:
        cpart, ev, used, nfix, verdict, em = run(N)
        if verdict == "contradiction":
            fail("C(N)[3^inf] = %s is not contained in E+ = %s at N=%d" % (cpart, ev, N))
        (conf if verdict == "confirmed" else inc).append(N)
        if em != ev:
            minus_differs.append(N)
        print("N=%4d genus=%3d  R-fixed symbols=%d  exponents of C(N)[3^inf]=%s  exponents of E+=%s  of E-=%s (%d primes)  %s"
              % (N, pc.genus_and_cusps(N)[0], nfix, cpart, ev, em, used, "CONFIRMED" if verdict == "confirmed" else "inconclusive"), flush=True)
    print("summary: %d levels; confirmed: %s; inconclusive: %s" % (len(levels), conf, inc))
    print("plus and minus kernels differ at: %s  (where they agree, the result does not depend on the sign "
          "convention for complex conjugation)" % minus_differs)
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
