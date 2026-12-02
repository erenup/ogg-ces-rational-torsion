# The single line left by the cusps at (3,18)

Let ζ=ζ₃, K=ℚ(ζ), λ=1−ζ. The all-prime computation in `PROOF.md` gives C=F₀ of order 20,253,807 and [T:C]|9. There is also a short prime-to-3 proof using the same split determinants: #J(𝔽₇)=1,640,558,367=3¹⁴·7³ and #J(𝔽₁₃)=177,180,303,636=2²·3¹⁷·7³. For ℓ outside {3,7} specialize at 7; for ℓ=7 specialize at 13, where the entire possible order 7³ is already in C. This uses neither reduction at the torsion prime nor an external finiteness computation. Below, C₃ and T₃ denote the actual subgroups at 3.

**Embedded upper plane.** On X with coordinate z the map to Z=X₁(18) is u=3z. Conjugating the group by this scaling gives the subgroup of Γ₁(18) whose upper-right entry is 0 mod 3. The entry mod 3 is additive and translation g:z↦z+1/3 generates the quotient, defined over K by its action on the infinity expansion. The cover has degree three and the rational infinity is totally ramified. Complex conjugation s of the rational model satisfies sgs=g⁻¹. Both (1+s)P and (1+s)gP are rational torsion when P∈T₃; by the rational mixed theorem at B=18,L=54 both belong to C_ℚ,₃. This is a theorem **over ℚ**, not a native assertion. From the integral cusp orbits C₃ has factors 3⁴,9³ and C_ℚ,₃ has factors 3²,9² (exponents here denote multiplicity).

The common compact basis uses signed bottom rows at level 54 modulo {1,17,19,35,37,53}; 36 geometric cusps and 20 compact coordinates. At inert 5 put E₅=H₅−(D₅+5)s. The order of its full three-primary torus kernel is 3¹⁶: its integer determinant is 81,030,458,862,864=3¹⁶·1,882,384. On the denominator-243 grid the kernel already has that order. Stack the membership rows for the two traces just stated. The successive group orders are 43,046,721; 4,782,969; 531,441. The last has factors 3⁴,9⁴. To construct the degree-preserving operators on paths, apply conjugation or translation to both ends and join by continued fractions. For both maps, multiplying each cusp-period column by the compact path matrix gives the period column of its geometrically transformed cusp, with the basepoint subtracted. A right Heilbronn computation and the left outgoing cosets give the same Hecke matrices here. The alternative pair split 7 and inert 11 with the two traces recovers exactly the same plane on this grid; the primary proof of exhaustiveness is the integer determinant at 5. The product computation starts instead with the six split and six conjugate operators in the upper-bound table and applies the two traces. It differs from the inert-5 computation in its operators, not in its compact surface or period library.

In this basis the following are numerators with common denominator **9**, not the integer multiples of points in the torus:

```
V1: 1 7 7 4 1 8 8 4 5 1 7 8 2 2 3 1 0 0 0 0
V2: 3 0 0 0 0 3 6 0 3 0 6 3 0 0 0 0 3 0 0 0
```

C₃+⟨V₁,V₂⟩ has order 531,441. Its generators satisfy all constraints, the nine cosets modulo C₃ are distinct, and 3Vᵢ∈C₃. Thus T₃/C₃ is embedded in this particular plane, not merely bounded in size. None of its eight nonzero cosets is declared rational by these constraints.

**Radicand and divisors.** Write η_d=η(du). Use

    f=η₃³η₆⁹/(η₁⁶η₉³η₁₈³),      h=η(9z)η(18z)³/[η(3z)²η(27z)η(54z)].

The eta exponents have weight zero; the two weighted sums and square product are (−24,−72,64) at level 18 and (−24,−24,4) at level 54. Thus these are modular units with rational expansions on the indicated models by the eta criterion. One has h³=f(3z) and h(z+1/3)=ζ⁻¹h(z) from its leading exponent and the Euler factors, so K(X)=K(Z)(h). In q=exp(2πiu), f has order −1 and leading coefficient 1. The constant of `CRITERION.md` is consequently fixed in K×/K×³ by normalizing the leading coefficient of each pushed function to one.

A key (a,c) is the primitive cusp column reduced by c mod the level and a mod gcd(c,level), then by the signed diamonds. In these coordinates δ=g_*−1 acts by (a,c)↦(3a+c,3c), and π pushes to the key of (3a,c), both *after primitive reduction*. Take the following K-stable degree-zero divisors Dᵢ (the entries displayed must be multiplied by **28**):

| | Nonzero coefficients of Dᵢ/28 on geometric keys |
|---|---|
| 1 | −12 at ∞; +3 at (1,2),(1,4),(1,8); +2 at (1,9),(2,9); −1 at (1,27) |
| 2 | −15 at ∞; +3 at (0,1),(0,5),(0,7),(1,9),(1,18) |

**Recognizing the cosets without compact coordinates.** Let U be the kernel cut out by E₅ and the two traces above. Then δ induces an injection U/C₃ → C₃/δ(C₃). Its image has basis the classes of D₁ and D₂ modulo δ(C₃); Vᵢ+C₃ is the unique preimage of the corresponding class. To check this, `plane-labels` first forms U from the operators, without the two proposed labels. Applying the integral deck difference to generators gives δ(U)⊆C₃ and orders 81 and 729 for δ(C₃) and δ(U), respectively. Their index is nine, the full order of U/C₃, so the induced map has trivial kernel. Multiplying the two displayed divisors by the full cusp-period matrix gives [Dᵢ]=δVᵢ. In particular 3[Dᵢ]=δ(3Vᵢ)∈δ(C₃) for both i. Of the nine pairs (a,b) modulo three, only (0,0) gives a[D₁]+b[D₂] in δ(C₃). This identifies both cosets using divisors on the curve, without specifying any basis of homology.

The full source and target cusp period denominators are 189 and 21. The source stable exponent is 63 and 28≡1 mod 9, 28≡0 mod 7. Multiplication by the **full**, unprojected period matrix checks [Dᵢ]=δVᵢ, not 3Vᵢ: the source numerator mod 189 equals 21 times the translated difference of the numerator over 9. The two split inversions at 109 and 163 agree on the source. The sixteen geometric target coefficients after push have zero class, and the functions below have exactly those divisors. This projection is essential: the 7-primary components of unprojected representatives need not vanish. The second choice of representatives in `TATE.md` solves the same two class equations.

**The algebraic functions.** Put L₀=ζ−1, M₀=2L₀, α=3L₀, β=3L̄₀, Δ=(β−α)/3, and use overbars for conjugation. On X₀(18) put x=η₁²η₆η₉/(η₂η₃η₁₈²), s₀=(η₁/η₉)³, s₁=s₀(2u). In denominator types 1,2,3,6,9,18 their orders are (1,0,0,0,0,−1), (2,1,0,0,−2,−1), (1,2,0,0,−1,−2) respectively; f has (−3,0,1,2,−2,−1). Thus x is a coordinate. At 1/2,1/3,1/6,1/9,1/12,1/15 its respective values are −3,M̄₀,L̄₀,−2,L₀,M₀. These labels come from the Dedekind eta transformation, not just the orders: the squared amplitudes are 9,12,3,4,3,12, and phases in units of π are 1,7/6,7/6,1,5/6,5/6. The same transformation gives s₀=β,α at 1/3,2/3 on X₀(9). Equality of divisors and the infinity coefficients now gives

    s₀=x²(x+3)/(x+2)²,   s₁=x(x+3)²/(x+2),   f=(x²+6x+12)(x²+3x+3)²/[x³(x+2)²].

Let r³=(s₀−α)/(s₀−β), with r(∞)=1. To identify this field, X₁(9)→X₀(9) has signed degree three, total ramification at its two denominator-three cusps and nowhere else (compare widths; there are no elliptic points). Both curves have genus zero by the index and cusp formula. Hence on X₁(9) the ratio is the cube of a function up to scalar; normalize at infinity. The resulting unique formal root is over K and descends by the q-expansion principle. The compositum of the X₀(18) and X₁(9) function fields over X₀(9) on this component is K(Z): the two subgroups intersect in Γ₀(18)∩(±Γ₁(9))=±Γ₁(18) (an odd diagonal entry congruent to ±1 modulo 9 has the same sign modulo 18). The maps are defined over K, and the degree of the compositum is unchanged after extending constants, since these are geometrically integral function fields. Pulled back to X₁(18), its cube has orders on the x-line not divisible by 3, so K(Z)=K(x,r) by degree. For the lower-right diamond the character sends 7 to ζ: at 2/3 the width-one positive stabilizer has lower right 7 and the ratio has a simple zero. Put R=r(2u), v=r(x−M̄₀)/(x−M₀). Matching cubes and infinity values gives

    r³=(x−M₀)²(x−L̄₀)/[(x−M̄₀)²(x−L₀)],
    R/r=(x−L₀)(x−M̄₀)/[(x−L̄₀)(x−M₀)],    v³=(x−M̄₀)(x−L̄₀)/[(x−M₀)(x−L₀)].

Use this order of nineteen functions:

    x, x+3, x+2, x−M₀, x−M̄₀, x−L₀, x−L̄₀, r, R,
    r−1, r−ζ, r−ζ², R−1, R−ζ, R−ζ², v, v−1, v−ζ, v−ζ².

They have no zeros or poles off the cusps: the shifts of a cubic root vanish only where its cube is 1; here r³−1=(β−α)/(s₀−β), similarly for R, and v³−1=−3Δ(x+2)/[(x−M₀)(x−L₀)]. At ∞ and −2 the matching shifts of r have orders 1,2; those of R have 2,1; those of v have 1,1. Define b₁,b₂ by the two exponent rows, each divided by the leading coefficient of the product at ∞:

```
 0 84 0 -12 40 26 -92 0 0 -14 46 0 -138   0 0 0   0 0  46
84  0 0   0 28 20 -12 0 0   0  0 0 -120  60 0 0 -60 0 120
```

The unnormalized leading coefficients in 1/x are 3⁻³⁰ and 1. To reproduce these and the following table, at ∞ the matching shifts have coefficients rΔ,RΔ,−vΔ (r,R,v here mean their limiting roots of unity); at −2 in t=x+2 they are rΔ/4,−RΔ/2,vΔ/2. Nonmatching shifts use their values. At a branch x=−2 or ∞ the limit of r is the character of a⁻¹ modulo 9. At x=−2, R/r=ζ² and v/r=ζ; at ∞ both ratios are 1. The table gives the orders of f,b₁,b₂, with repeated keys denoting an entry **per geometric point**. The last column is the complete local norm condition on b₁ᵃb₂ᵇ after normalization at infinity.

| Key(s) | x | ord f | ord b₁ | ord b₂ | Condition |
|---|---|---:|---:|---:|---|
| (1,0)=∞ | ∞ | −1 | −336 | −420 | none after anchor |
| (5,0) | ∞ | −1 | 0 | 0 | none |
| (7,0) | ∞ | −1 | 0 | 0 | none |
| (1,9) | −2 | −2 | −28 | 0 | a+b=0 |
| (2,9) | −2 | −2 | 0 | 0 | a+b=0 |
| (4,9) | −2 | −2 | 0 | 0 | a+b=0 |
| (1,3) | M̄₀ | 3 | 56 | 84 | split |
| (1,6) | L̄₀ | 6 | 0 | 84 | split |
| (1,12) | L₀ | 6 | 0 | 0 | split |
| (1,15) | M₀ | 3 | 56 | 0 | split |
| (0,1),(0,5),(0,7) | 0 | −3 | 0 | 84 | split |
| (1,2),(1,4),(1,8) | −3 | 0 | 84 | 0 | split |

Column multiplication verifies div(bᵢ)=π_*Dᵢ at every key. At −2 the leading coefficient of f in x+2 is −1/2; at ∞ in 1/x it is 1. In the ramified test β₀/α₀ʲ of `CRITERION.md`, strips of 2, λ and the residual root ±ζᵉ give the three cube coordinates (v₂,vλ,e) mod 3. Each of the two products has signature (1,0,0) at each −2 point and (0,0,0) at the three infinity points. Only S-units occur in these six evaluations; the infinity restriction on the arbitrary scalar is in **all** K×/K×³. Splitting in the last six closed fibres can also be seen without a choice of analytic local parameter: the three source primes above each target geometric key have the same K-orbit length as that key (check on all source columns). Thus the ten rational and two degree-three closed cusps leave precisely (0,0),(1,2),(2,1). The quotient of two functions, rather than its separate factors, is tested on the remaining line.

**The closed point.** Modulo global cubes one reads from the normalized exponents

    b₂ ≡ B=(x−M̄₀)/(x−L₀),    b₁ ≡ B G,    G=(x−L̄₀)(r−1)(r−ζ)(v−ζ²)/λ³.

The second expression uses Δ(1−ζ)(1−ζ²)=λ³ for its anchor. The residual line tests G and G⁻¹. At x=ζ² one obtains r³=D=(−19−99ζ)/98, v/r=(9+10ζ)/13, f=(−20−44ζ)/3 and B=1+3ζ/2. As v₂(D)=−1 this is one degree-three closed point with residue field k=K(r), not a K-rational point. Its fibre norm is the norm over k(∛f)/k. Use the place of k above λ with r near r₀=−6+7ζ: vλ(r₀³−D)=11 and vλ(3r₀²)=2, so a root lies within valuation ≥9. The three small factors r−1,r−ζ,v−ζ² have valuations 1,3,2. Substitution thus loses at most 3 in relative precision and gives vλ(G)=3. Put d=4+5ζ; vλ(d)=1 and fλ³/d≡±1 mod 9. The residue field at this number-field place is tested in its completion Kλ. The corresponding cubic extension is Kλ(Y), Y³=d.

**Cube lemma.** Here and for the Tate test, 1+λ⁴𝒪 consists of cubes: insert 1+λ²y, divide the cubing equation by λ⁴ and use the nonzero derivative 3/λ² mod λ. Also (9)=(λ⁴). Eisenstein and distinct valuations mod 3 of the terms A,BY,CY² give the full integral basis 1,Y,Y². Divide a proposed norm t by d^{vλ(t)}. For a unit the determinant is A³+dB³+d²C³−3dABC with A a unit. Enumerating all 54·81² triples mod 9 and choosing the sign whose residue mod λ is 1 gives exactly

    (0,7) (1,0) (1,3) (1,6) (2,5) (3,1) (5,5) (6,4) (8,5),

in coefficient pairs for 1,ζ. A lifted witness suffices to this precision by the cube lemma; the sign is itself a cube. For the pair (1,2) the normalized unit key is (0,1), not on the list; for (2,1) it is (8,8), also absent. Thus the residue norm fails at this one completion of k. A global norm in K(Z) would have survived the horizontal specialization and this number-field completion. Both nonzero cosets on the line are excluded. The distinct Tate specialization in `TATE.md` also excludes them; **either one suffices**. Therefore T₃=C₃ and the all-prime bound gives the group in `STATEMENT.md`.
