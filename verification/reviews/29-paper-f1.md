
# Referee report F1: §14 ($`J_1(p^a)`$): Lemma 14.6, the Galois orbits of cusps, the point of order 2 on $`X_1(49)`$

## 0. Hashes (checked with sha256sum; both match)
- `torsion_modular_jacobians.tex`: `8d3adfef735262cb67682bd6dc6655a04f2759ee62dbfffcba173769822d4f59`
- `sec_j1pp.tex`: `515469fadde9a4fb19c7990573850cac5aa3ad13f152ca5d791db59276e01f73`

Numbering, from the compiled PDF:
- (14.1) = ppdiam, (14.2) = ppgal, (14.3) = pporbits, (14.4) = ppLambda, (14.5) = pporder, (14.6) = ppindex.
- Lemma 14.6 = lem:ppunits, Prop. 14.9 = prop:ppindex, Remarks 14.10 = rem:pp, Remarks 15.2 = rem:final.

## 1. Item 2: cusps and $`G_\mathbb Q`$-orbits (sec_j1pp.tex:39–60) — **CORRECT**

**Cusps.** The cusps are $`\Gamma_1(N)\backslash\mathrm{SL}_2(\mathbb Z)/\langle\pm T\rangle`$. The reduction map is onto, $`\Gamma_1(N)`$ is the full preimage of $`\{(1\,b;0\,1)\}`$, and a class modulo right multiplication by $`T`$ is fixed by its first column. So a cusp is a primitive $`(x,y)`$ mod $`N`$ under $`(x,y)\sim(x+by,y)\sim(-x,-y)`$. With $`d=\gcd(y,N)`$ the class is $`\pm(x\bmod d,\,y\bmod N)`$ with $`\gcd(x,d)=1`$. This is lines 39–42.

**Galois action.** Let $`\varepsilon(\sigma)=t`$. Then (recip) gives $`\sigma(f\circ\gamma)=f\circ(\alpha_t^{-1}\gamma\alpha_t)`$, and this matrix has first column $`(x,y/t)`$. That is (14.2).

**Orbits for $`N=p^a`$.** $`g_t`$ fixes $`x\bmod d`$ and moves $`y/d`$ through all of $`(\mathbb Z/(N/d))^\times`$.
- $`1<d<N`$: since $`d\ge5`$, $`x\not\equiv-x`$, so the sign merges nothing. There are $`\varphi(d)/2`$ orbits, indexed by $`(\mathbb Z/d)^\times/\pm1`$, each of size $`\varphi(N/d)`$.
- $`d=1`$: one orbit of size $`\varphi(N)/2`$.
- $`d=N`$: $`\varphi(N)/2`$ fixed cusps.

So:
- the rational cusps are exactly the $`[x,0]`$, and they lie over $`\infty`$ of $`X_0(N)`$;
- the number of orbits is $`1+\sum_{i=1}^{a-1}\varphi(p^i)/2+\varphi(p^a)/2=1+(N-1)/2`$;
- the number of non-rational orbits is $`k=1+(p^{a-1}-1)/2`$ (line 255).

Every claim at lines 53–60 and 255 agrees. The counting step after "Consequently" is left to the reader (O4).

**Brute force (`check_orbits.py`).** Observed {(d, orbit size): number of orbits}, all equal to the text's formula:

| N | observed |
|---|---|
| 5 | {(1,2):1, (5,1):2} |
| 7 | {(1,3):1, (7,1):3} |
| 11 | {(1,5):1, (11,1):5} |
| 13 | {(1,6):1, (13,1):6} |
| 25 | {(1,10):1, (5,4):2, (25,1):10} |
| 49 | {(1,21):1, (7,6):3, (49,1):21} |
| 121 | {(1,55):1, (11,10):5, (121,1):55} |
| 125 | {(1,50):1, (5,20):2, (25,4):10, (125,1):50} |
| 169 | {(1,78):1, (13,12):6, (169,1):78} |
| 343 | {(1,147):1, (7,42):3, (49,6):21, (343,1):147} |

The checker also confirms:
- the cusp counts $`\tfrac12\sum_{d\mid N}\varphi(d)\varphi(N/d)`$;
- the class invariants;
- the indexing by $`(\mathbb Z/d)^\times/\pm1`$;
- the set of rational cusps, and that they lie over $`\infty`$;
- the value of $`k`$;
- compatibility with (Lig) on $`X_0(N)`$;
- that $`g_t`$ commutes with the diamond operators.

## 2. Item 1: Lemma 14.6 (sec_j1pp.tex:132–149) — **CORRECT WITH FIXES**

**Own derivation of (14.5).**
- Write $`\mathrm{diag}(N,1)\gamma=\gamma'(d\ B;0\ N/d)`$. Then $`E_g=-g_{(g/N,0)}(Nz)`$ and $`(g/N,0)\gamma'=(gx/d,*)`$.
- The cusp is regular of width $`N/d`$.
- So the order is $`(N/d)(d^2/N)B(\{gx/d\})/2=\tfrac d2B(\{xg/d\})`$. In particular it is $`1/12`$ at $`[0,1]`$.

**Own proof of the lemma.**
- **Injectivity:** $`u_m=\pm q^{b_m}\prod_{N\nmid n}(1-q^n)^{m(n)}`$.
- **Rank:** $`\Lambda_N`$ has index $`12N`$, so rank $`(N-1)/2`$. This equals (number of orbits − 1), so the image has finite index.
- **Saturation:** with $`f^k=c\,u_m`$ and $`k`$ minimal, $`l`$-adic unit parts give $`m=lm'`$ and then $`f^{k/l}=c'u_{m'}`$.
- **Exponent alone gives $`m'\in\Lambda_N`$:** put $`K=(S_2-NS_1)/2\in\mathbb Z`$. Then $`b_{m'}=K/N+NS_0/12`$. Because $`\gcd(N,12)=1`$, $`b_{m'}\in\mathbb Z`$ if and only if $`12\mid S_0`$ and $`N\mid S_2`$. So the step at $`[0,1]`$ is redundant but harmless.
- **Surjectivity onto principal divisors:** by (K).

**Comparison with the text.** Every step is correct, line by line. Points to note:
- (R1, required) Line 146 is the $`q`$-exponent of $`u_{m'}`$ only for representatives $`0<g<N`$. For $`g`$ outside $`(0,N)`$ the product at line 99 has factors $`1-q^{-k}`$, and the leading exponent changes (negative control). Lines 101–102 never fix the representatives.
- Line 147, "is an integer": the reason ($`T\in\Gamma_1(N)`$) is not stated (O1).
- The "onto" half of the isomorphism needs one line via (K) (O2).
- Yang's criterion ($`u_m`$ is $`\Gamma_1(N)`$-invariant for $`m\in\Lambda_N`$) is cited, not proved, and is out of scope. The exact checks below are consistent with it.

**Exact checks (`check_units.py`, N = 5, 7, 11, 13, 25, 49, 121, 125).**
- Brute-force widths equal $`N/d`$; no irregular cusps.
- (14.5) equals the mechanised Siegel derivation at every cusp and for every $`g`$, and is independent of the class representative.
- $`\sum_{\text{cusps}}\operatorname{ord}E_g=0`$, and $`\operatorname{ord}_{[0,1]}E_g=1/12`$.
- The identity at line 146 holds, and $`E_{g+N}=E_{-g}=-E_g`$ as formal products.
- An explicit basis of $`\Lambda_N`$ has index $`12N`$. For it, $`\operatorname{div}u_m`$ is integral, of degree 0 and $`G_\mathbb Q`$-stable, and $`b_m\in\mathbb Z`$.
- The determinant is nonzero, so the rank is $`(N-1)/2=\#\text{orbits}-1`$.
- On 3000 pseudo-random vectors, $`b_m\in\mathbb Z\Leftrightarrow m\in\Lambda_N`$.
- Negative controls: wrong order formula, wrong width, $`u_{e_1}`$, $`12e_1`$, wrong normalisation, representative $`g=N+1`$.

## 3. Item 3: direct proof of the order-2 point (sec_j1pp.tex:286–292) — **CORRECT**

**Own derivation.**
1. $`X_0(49)`$: $`\mu=56`$, $`\nu_2=0`$, $`\nu_3=2`$, $`\nu_\infty=8`$, so the genus is 1.
2. $`\eta(z)/\eta(49z)`$ satisfies (Lig). Its orders are $`2`$, $`0`$, $`-2`$ at the cusps of level 1, 7, 49, so its divisor is $`2((0)-(\infty))`$. Since the genus is 1, $`(0)-(\infty)`$ is not principal, so its class has order exactly 2.
3. $`\deg\pi=21`$. Ramification is $`e=1`$ over $`0`$ and over $`\infty`$, and $`e=7`$ over each level-7 cusp; $`\sum e=21`$ over every cusp. So $`\pi^*(0)=Z_0`$, a single $`G_\mathbb Q`$-orbit, and $`\pi^*(\infty)=Z_\infty`$, the 21 rational cusps.
4. $`2(Z_0-Z_\infty)`$ is principal. Also $`\pi_*(Z_0-Z_\infty)=21((0)-(\infty))`$ and 21 is odd. So the class has order exactly 2, and it lies in $`C^{\mathrm{rat}}(49)`$.
5. With representatives $`1\le g\le24`$, $`m=(1,\dots,1)\in\Lambda_{49}`$ and $`u_m=q^{-2}\prod_{49\nmid n}(1-q^n)=\eta(z)/\eta(49z)`$, with $`\operatorname{div}u_m=2(Z_0-Z_\infty)`$.

**Comparison with the text.** Everything at lines 286–292 agrees. The text proves "not in $`C^\infty(49)`$" through the oddness of the computed order $`|C^\infty(49)|`$. That order comes from the Smith-normal-form computation, so this part is not "direct", although it is correct.

Two independent arguments for non-membership:
- **Pushforward (fully direct, O5).** Every rational cusp lies over $`\infty`$, so $`\pi_*(C^\infty(49))=0`$. But $`\pi_*[Z_0-Z_\infty]=[(0)-(\infty)]\ne0`$.
- **Via Lemma 14.6.** For $`m\in\Lambda_{49}`$, the sum of the coefficients of $`\operatorname{div}u_m`$ over the four non-rational orbits is $`2\sum_{7\mid g}m_g-2\sum m/12`$, which is even. The checker finds this as the unique parity functional $`(1,1,1,1)`$.

**Exact checks (`check_x1_49.py`).** Everything in steps 1–5 was checked; in addition:
- the power-series identity $`\prod_{g\le24}E_g=\eta(z)/\eta(49z)`$, exactly up to $`q^{400}`$;
- $`C^{\mathrm{rat}}(49)=\mathbb Z/7\times\mathbb Z/52367710906884085342`$;
- $`C^\infty(49)=\mathbb Z/7\times\mathbb Z/26183855453442042671`$, of odd order $`7^3\cdot113\cdot2437\cdot1940454849859`$;
- $`\mathbb Z^4/\mathrm{pr}(\mathcal P)=\mathbb Z/2`$, with $`(1,0,0,0)\notin\mathrm{pr}(\mathcal P)\ni(2,0,0,0)`$.

It also reproduces the other parts of Prop. 14.9:
- (a) $`C^{\mathrm{rat}}(25)=C^\infty(25)=\mathbb Z/227555`$;
- (c) $`C^{\mathrm{rat}}(121)/C^\infty(121)=\mathbb Z/25`$, with $`C^{\mathrm{rat}}(121)=[11,121,605,c]`$ and $`C^\infty(121)=[11,121,121,c/5]`$.

Negative controls: $`\eta(z)/\eta(7z)`$, an even claimed order, known Smith forms, lattice membership, $`e_1`$, a perturbed series.

## 4. Uses of the three items

| location | use | justified? |
|---|---|---|
| sec_j1pp:139 | (14.3) | yes |
| sec_j1pp:254–262 | (14.6); $`\mathcal P`$ = all principal $`G_\mathbb Q`$-stable cuspidal divisors; $`k`$ | yes |
| sec_j1pp:264–284 | Prop. 14.9 values | yes, reproduced exactly; table comparisons with [DEHMZ], [Yang2] not checked |
| sec_j1pp:14 | groups differ in general | yes |
| sec_j1pp:296–306 | Remark 14.10(1) | yes as mathematics; citing Cor. 14.2 is unnecessary for existence (O6); the wording of [Yang2, §1] question (1) was not checked |
| sec_intro:48–52 and :108–112 | index 2 and 25; order-2 point | yes |
| sec_final:59–60 | units are the $`u_m`$ up to constants | yes, also for $`a=1`$ |
| abstract, torsion_modular_jacobians.tex:80–82 | "strictly larger ... at 49 and 121" | yes |

Theorem 14.1 and Corollary 14.2 do not use Lemma 14.6, (14.3) or item 3. They use only (14.2) and the cited membership $`u_m\in U^1(N)`$.

## 5. Fixes

**Required (minor)**
- **R1** (sec_j1pp:101–102, affecting :146 and :291). Fix the representatives, e.g. $`1\le g\le(N-1)/2`$. The line-146 exponent formula, and the exact equality $`\eta(z)/\eta(49z)=u_m`$ (otherwise it holds only up to sign), need them.

**Optional**
- **O1** (:147). State why the exponent is an integer: $`T\in\Gamma_1(N)`$, or $`f^{k/l}\in\mathbb Q((q))`$.
- **O2** (:132–134). Add one line for surjectivity via (K).
- **O3** (:144). The $`[0,1]`$ step is redundant, since $`\gcd(N,6)=1`$.
- **O4** (:53). Add one clause justifying the orbit count.
- **O5** (:290–291). Use the pushforward argument so that non-membership in $`C^\infty(49)`$ is direct.
- **O6** (:296). Prop. 14.9(b) alone gives existence; clarify the role of Cor. 14.2.

## 6. Checkers

All are public checker files:
- Python 3.12.10, standard library only (integers, `Fraction`, `gcd`), no `assert`.
- They fail closed: exit 1 on any failure, an unexpected check count, or an exception.
- Outputs are byte-identical under `-I` and `-I -O`.

| file | sha256 |
|---|---|
| `check_orbits.py` | `238e1818a41bcc692ccc14024de9aa8e8e07c58f2c2062678508aab76d337ea0` |
| `check_units.py` | `ee0f2388dee10428243ea843e9658c7c389c8a6f29ad304cd352a2bfc993b771` |
| `check_x1_49.py` | `1d99511ee57bd6e130ce74b413f307a279c55361cb54d7e112df0a5c840bcef4` |
| `mutation_test.py` | `ecfbe009ca3ca9892d454628a095d94628bb3759c419904069d0089630e9a9f9` |

Commands and results:
```
python3 -I    check_orbits.py > check_orbits.I.txt    # RESULT: PASS (120 checks), exit 0
python3 -I -O check_orbits.py > check_orbits.IO.txt   # identical
python3 -I    check_units.py  > check_units.I.txt     # RESULT: PASS (118 checks), exit 0
python3 -I -O check_units.py  > check_units.IO.txt    # identical
python3 -I    check_x1_49.py  > check_x1_49.I.txt     # RESULT: PASS (30 checks), exit 0
python3 -I -O check_x1_49.py  > check_x1_49.IO.txt    # identical
python3 -I mutation_test.py the public checker directory             # all 6 injected errors cause exit 1, RESULT: FAIL
```

`mutation_test.py` injects six errors in memory: halved orbit sizes, Galois action on the numerator, wrong order formula, wrong $`\Lambda_N`$, wrong $`C^\infty(49)`$, and a raised exception. The checkers on disk are not modified.

Output hashes (the `-I` and `-I -O` outputs are identical):

| output | sha256 |
|---|---|
| orbits | `1d890dc7758fed9821e6231001aaed09f63c528e0fccfc6a82848be71f02d122` |
| units | `577ae99651f546f89cba9c39a2f2de9c49091cd66dfc1226baaaa97fc22ec76a` |
| x1_49 | `2b806f22ca73cdb808bc6ab8482fbfa0e9536aeb8d124aee7c7672c4220e2090` |
| mutation | `d4c42a76bfe80b981f5aa5ab6b7ee6cf30591e23f480fafea47d8371c8530775` |

The full outputs are in the `*.I.txt` files.

## 7. Overall verdict: **ACCEPT WITH MINOR FIXES**
