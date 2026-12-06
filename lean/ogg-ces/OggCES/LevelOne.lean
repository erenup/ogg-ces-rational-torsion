import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Theorem C on the rational function field of the level-one modular curve

In the coordinate `j`, the function field is `ℚ(j)`, and the only cusp is infinity.
The finite closed points of the affine line correspond to *all* monic irreducible
polynomials, including those of degree greater than one. The argument below takes
place in `RatFunc K` and in fact works over every field.
-/

section

namespace OggCES.LevelOne

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Order at the finite closed point given by a monic irreducible `P`,
for a nonzero rational function in reduced form. -/
noncomputable def finiteOrder (f : RatFunc K) (P : K[X]) : ℤ :=
  ((normalizedFactors f.num).count P : ℤ) - (normalizedFactors f.denom).count P

private theorem polynomial_power (a : K[X]) (n : ℕ)
    (h : ∀ P ∈ normalizedFactors a, n ∣ (normalizedFactors a).count P) :
    ∃ g : K[X], a = C a.leadingCoeff * g ^ n := by
  let s := normalizedFactors a
  refine ⟨∏ P ∈ s.toFinset, P ^ (s.count P / n), ?_⟩
  conv_lhs => rw [← leadingCoeff_mul_prod_normalizedFactors a]
  congr 1
  rw [Finset.prod_multiset_count, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro P hP
  rw [← pow_mul, Nat.div_mul_cancel (h P (Multiset.mem_toFinset.mp hP))]

/-- On the affine line, divisibility of every finite order by `n` yields an
`n`-th power up to a nonzero scalar, over the original coefficient field.
Taking `K = ℚ` and the coordinate `X = j` gives the function-field case of
Theorem C at level one (with modular unit equal to one). -/
theorem eq_const_mul_pow_of_finite_orders (f : RatFunc K) (hf : f ≠ 0)
    (n : ℕ) (hn : 0 < n)
    (h : ∀ P : K[X], P.Monic → Irreducible P → (n : ℤ) ∣ finiteOrder f P) :
    ∃ c : K, c ≠ 0 ∧ ∃ g : RatFunc K, g ≠ 0 ∧ f = RatFunc.C c * g ^ n := by
  have hnum := RatFunc.num_ne_zero hf
  have hden := f.denom_ne_zero
  have noCommon (P : K[X]) (hp : P ∈ normalizedFactors f.num)
      (hq : P ∈ normalizedFactors f.denom) : False := by
    obtain ⟨hirr, _, hdvd⟩ := (Polynomial.mem_normalizedFactors_iff hnum).mp hp
    exact hirr.not_isUnit (f.isCoprime_num_denom.isUnit_of_dvd' hdvd
      ((Polynomial.mem_normalizedFactors_iff hden).mp hq).2.2)
  obtain ⟨a, ha⟩ := polynomial_power f.num n (by
    intro P hp
    obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hnum).mp hp
    have hd := h P hm hirr
    simp [finiteOrder, Multiset.count_eq_zero_of_notMem (noCommon P hp)] at hd
    exact_mod_cast hd)
  obtain ⟨b, hb⟩ := polynomial_power f.denom n (by
    intro P hp
    obtain ⟨hirr, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hden).mp hp
    have hd := h P hm hirr
    simp [finiteOrder, Multiset.count_eq_zero_of_notMem (fun hq => noCommon P hq hp)] at hd
    exact_mod_cast hd)
  let g := algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b
  have heq : f = RatFunc.C (f.num.leadingCoeff / f.denom.leadingCoeff) * g ^ n := by
    calc
      f = algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom :=
        f.num_div_denom.symm
      _ = _ := by
        conv_lhs => rw [ha, hb]
        simp only [g, map_mul, map_pow, RatFunc.algebraMap_C, map_div₀, div_pow]
        exact mul_div_mul_comm _ _ _ _
  refine ⟨_, div_ne_zero (leadingCoeff_ne_zero.mpr hnum) (leadingCoeff_ne_zero.mpr hden),
    g, ?_, heq⟩
  intro hg
  apply hf
  simp [hg, zero_pow (Nat.ne_of_gt hn)] at heq
  exact heq

/-- The finite closed points of the projective line, in its affine coordinate. -/
abbrev FinitePoint (K : Type*) [Field K] := {P : K[X] // P.Monic ∧ Irreducible P}

theorem finiteOrder_mul (P : K[X]) {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    finiteOrder (x * y) P = finiteOrder x P + finiteOrder y P := by
  have he := congrArg (fun a : K[X] => (normalizedFactors a).count P) (x.num_denom_mul y)
  simp only [normalizedFactors_mul (RatFunc.num_ne_zero (mul_ne_zero hx hy))
    (mul_ne_zero x.denom_ne_zero y.denom_ne_zero),
    normalizedFactors_mul x.denom_ne_zero y.denom_ne_zero,
    normalizedFactors_mul (mul_ne_zero (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy))
      (x * y).denom_ne_zero,
    normalizedFactors_mul (RatFunc.num_ne_zero hx) (RatFunc.num_ne_zero hy),
    Multiset.count_add] at he
  unfold finiteOrder
  omega

private noncomputable def orderHom (P : K[X]) : (RatFunc K)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (finiteOrder (u : RatFunc K) P)
  map_one' := by simp [finiteOrder]
  map_mul' x y := congrArg Multiplicative.ofAdd (finiteOrder_mul P x.ne_zero y.ne_zero)

private noncomputable def degreeHom : (RatFunc K)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (u : RatFunc K).intDegree
  map_one' := by simp
  map_mul' x y := congrArg Multiplicative.ofAdd (RatFunc.intDegree_mul x.ne_zero y.ne_zero)

private noncomputable def pointFunction (P : FinitePoint K) : (RatFunc K)ˣ :=
  Units.mk0 (algebraMap K[X] (RatFunc K) P.val) (RatFunc.algebraMap_ne_zero P.prop.2.ne_zero)

private theorem order_pointFunction (P Q : FinitePoint K) :
    ((orderHom Q.val) (pointFunction P)).toAdd = if P = Q then 1 else 0 := by
  change finiteOrder (algebraMap K[X] (RatFunc K) P.val) Q.val = _
  simp [finiteOrder, normalizedFactors_irreducible P.prop.2, P.prop.1.normalize_eq_self,
    Subtype.ext_iff, Multiset.count_singleton]
  split <;> split <;> simp_all

/-- In the standard closed-point coordinates of the projective line, every
degree-zero divisor is principal. The integer at infinity has weight one and a
finite closed point has weight equal to the degree of its irreducible polynomial.
The witness is the product of those polynomials to their prescribed orders. -/
theorem degree_zero_divisor_is_principal
    (D : FinitePoint K →₀ ℤ) (atInfinity : ℤ)
    (hdeg : D.sum (fun P a => a * (P.val.natDegree : ℤ)) + atInfinity = 0) :
    ∃ f : (RatFunc K)ˣ, (∀ P : FinitePoint K, finiteOrder (f : RatFunc K) P.val = D P)
      ∧ -(f : RatFunc K).intDegree = atInfinity := by
  let f : (RatFunc K)ˣ := ∏ P ∈ D.support, pointFunction P ^ D P
  refine ⟨f, ?_, ?_⟩
  · intro Q
    change ((orderHom Q.val) f).toAdd = D Q
    simp only [f, map_prod, map_zpow, toAdd_prod,
      toAdd_zpow, order_pointFunction, zsmul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split <;> simp_all
  · have he : ((degreeHom (K := K)) f).toAdd =
        D.sum (fun P a => a * (P.val.natDegree : ℤ)) := by
      change ((degreeHom (K := K)) (∏ P ∈ D.support, pointFunction P ^ D P)).toAdd = _
      simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow,
        zsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro P _
      change D P * (algebraMap K[X] (RatFunc K) P.val).intDegree = _
      rw [RatFunc.intDegree_polynomial]
    change (f : RatFunc K).intDegree = _ at he
    omega

end OggCES.LevelOne
