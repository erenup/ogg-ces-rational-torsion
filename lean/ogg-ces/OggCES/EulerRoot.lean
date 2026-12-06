/-
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Euler coordinates for normalized power series

The coordinate with index `i` is the exponent of `1 - X^(i+1)`.
The binomial series defines this factor even for a genuine p-adic exponent.
Finite products stabilize coefficient by coefficient. Their first changing
coefficient recovers the exponent, giving existence and uniqueness of the
coordinates without division in the coefficient ring.
-/

section
noncomputable section

namespace OggCES.J0.EulerRoot

open PowerSeries

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Binomial interpretation of the factor `(1 - X^(i+1))^a`. -/
def factor (i : ℕ) (a : R) : PowerSeries R :=
  expand (i+1) (Nat.succ_ne_zero i) (rescale (-1 : R) (binomialSeries R a))

theorem factor_add (i : ℕ) (a b : R) : factor i (a+b) = factor i a * factor i b := by
  simp [factor]

@[simp] theorem factor_zero (i : ℕ) : factor i (0 : R) = 1 := by simp [factor]

theorem factor_nat (i n : ℕ) : factor i (n : R) = (1 - X ^ (i+1)) ^ n := by
  simp [factor, sub_eq_add_neg]

@[simp] theorem constantCoeff_factor (i : ℕ) (a : R) : constantCoeff (factor i a) = 1 := by
  rw [factor, constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply]
  simp

/-- The binomial factor for any signed integer is the ordinary integer power
of the normalized unit `1-X^(i+1)`. -/
theorem factor_int (i : ℕ) (z : ℤ) :
    ∃ u : (PowerSeries R)ˣ, (u : PowerSeries R) = 1 - X^(i+1) ∧
      factor i (z : R) = ((u^z : (PowerSeries R)ˣ) : PowerSeries R) := by
  have hunit : IsUnit (factor i (1 : R)) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨u, hu⟩ := hunit
  have hu' : (u : PowerSeries R) = 1 - X^(i+1) := hu.trans (by
    simpa using factor_nat (R := R) i 1)
  refine ⟨u, hu', ?_⟩
  cases z with
  | ofNat n => simp [factor_nat, hu']
  | negSucc n =>
    have h : factor i (Int.negSucc n : R) * (u : PowerSeries R) ^ (n+1) = 1 := by
      rw [hu', ← factor_nat, ← factor_add]
      simp
    apply (Units.isUnit (u^(n+1))).mul_left_inj.mp
    change factor i (Int.negSucc n : R) * (u : PowerSeries R)^(n+1) =
      ((u^(Int.negSucc n) : (PowerSeries R)ˣ) : PowerSeries R) * (u : PowerSeries R)^(n+1)
    rw [h]
    norm_cast
    simp

private theorem coeff_factor_below (i : ℕ) (a : R) {j : ℕ} (hj : j ≤ i) :
    coeff j (factor i a) = coeff j (1 : PowerSeries R) := by
  by_cases h : j = 0
  · subst j
    simp
  · simp only [coeff_one, h, ↓reduceIte]
    exact coeff_expand_of_not_dvd _ _ _ (fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
      omega)

private theorem coeff_factor_first (i : ℕ) (a : R) : coeff (i+1) (factor i a) = -a := by
  simpa [factor, smul_eq_mul] using
    (coeff_expand_mul (i+1) (Nat.succ_ne_zero i) (rescale (-1 : R) (binomialSeries R a)) 1)

omit [BinomialRing R] in
private theorem coeff_mul_congr_right (f : PowerSeries R) {g h : PowerSeries R} {n : ℕ}
    (heq : ∀ j ≤ n, coeff j g = coeff j h) : coeff n (f*g) = coeff n (f*h) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [heq ab.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; omega)]

private theorem coeff_mul_factor_stable (f : PowerSeries R) (i : ℕ) (a : R) {n : ℕ}
    (hn : n ≤ i) : coeff n (f * factor i a) = coeff n f := by
  simpa using coeff_mul_congr_right f (n := n) (fun j hj => coeff_factor_below i a (hj.trans hn))

/-- Partial Euler product through degree `n`. -/
def partialProduct (e : ℕ → R) (n : ℕ) : PowerSeries R :=
  ∏ i ∈ Finset.range n, factor i (e i)

@[simp] theorem prefix_succ (e : ℕ → R) (n : ℕ) :
    partialProduct e (n+1) = partialProduct e n * factor n (e n) := by simp [partialProduct, Finset.prod_range_succ]

@[simp] theorem constantCoeff_prefix (e : ℕ → R) (n : ℕ) : constantCoeff (partialProduct e n) = 1 := by
  simp [partialProduct]

/-- The coefficient of degree `n` sees only the first `n` factors. -/
def product (e : ℕ → R) : PowerSeries R := mk fun n => coeff n (partialProduct e n)

theorem coeff_prefix_stable (e : ℕ → R) {k n : ℕ} (hk : k ≤ n) :
    coeff k (partialProduct e n) = coeff k (product e) := by
  induction n, hk using Nat.le_induction with
  | base => simp [product]
  | succ n hn ih => rw [prefix_succ, coeff_mul_factor_stable _ _ _ hn, ih]

/-- Stabilization also holds for unordered products over arbitrary finite supersets. -/
theorem coeff_finset_stable (e : ℕ → R) (n : ℕ) (s : Finset ℕ) (hs : Finset.range n ⊆ s) :
    coeff n (∏ i ∈ s, factor i (e i)) = coeff n (product e) := by
  have htail (t : Finset ℕ) (ht : ∀ i ∈ t, n ≤ i) :
      coeff n ((∏ i ∈ t, factor i (e i)) * partialProduct e n) =
        coeff n (partialProduct e n) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, mul_assoc, mul_comm (factor i _),
        coeff_mul_factor_stable _ _ _ (ht i (Finset.mem_insert_self _ _))]
      exact ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
  rw [← Finset.prod_sdiff hs, ← coeff_prefix_stable e (le_refl n)]
  apply htail
  intro i hi
  exact Nat.le_of_not_gt (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr h))

open scoped PowerSeries.WithPiTopology in
/-- The stable product is the infinite product in the coefficientwise topology. -/
theorem hasProd_factor [TopologicalSpace R] (e : ℕ → R) :
    HasProd (fun i => factor i (e i)) (product e) := by
  apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr
  intro n
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (Finset.range n)] with s hs
  exact (coeff_finset_stable e n s hs).symm

@[simp] theorem constantCoeff_product (e : ℕ → R) : constantCoeff (product e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [product, partialProduct]

@[simp] theorem product_zero : product (fun _ => (0 : R)) = 1 := by
  ext n
  simp [product, partialProduct]

theorem product_add (a b : ℕ → R) :
    product (fun i => a i + b i) = product a * product b := by
  ext n
  have h : partialProduct (fun i => a i + b i) n = partialProduct a n * partialProduct b n := by
    simp [partialProduct, factor_add, Finset.prod_mul_distrib]
  rw [← coeff_prefix_stable _ (le_refl n), h, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coeff_prefix_stable a (show ab.1 ≤ n by omega),
    coeff_prefix_stable b (show ab.2 ≤ n by omega)]

theorem product_nsmul (a : ℕ → R) (m : ℕ) :
    product (fun i => m • a i) = (product a)^m := by
  induction m with
  | zero => simp
  | succ m ih => simpa only [succ_nsmul, pow_succ, ← ih] using
      product_add (fun i => m • a i) a

private theorem coeff_mul_factor_first (f : PowerSeries R) (i : ℕ) (a : R) :
    coeff (i+1) (f * factor i a) = coeff (i+1) f - coeff 0 f * a := by
  calc
    _ = coeff (i+1) (f * (1 - C a * X ^ (i+1))) := by
      apply coeff_mul_congr_right
      intro j hj
      rw [map_sub, coeff_C_mul_X_pow]
      by_cases h : j = i+1
      · subst j
        simp [coeff_factor_first, coeff_one]
      · simpa only [h, ↓reduceIte, sub_zero] using
          coeff_factor_below i a (j := j) (by omega)
    _ = _ := by
      rw [mul_sub, mul_one, map_sub, mul_left_comm f, coeff_C_mul, coeff_mul_X_pow']
      simp [mul_comm]

/-- The triangular relation that determines each next Euler exponent. -/
theorem coeff_product_succ (e : ℕ → R) (n : ℕ) :
    coeff (n+1) (product e) = coeff (n+1) (partialProduct e n) - e n := by
  rw [← coeff_prefix_stable _ (le_refl (n+1)), prefix_succ, coeff_mul_factor_first]
  simp

private theorem prefix_congr {a b : ℕ → R} {n : ℕ} (h : ∀ i < n, a i = b i) :
    partialProduct a n = partialProduct b n := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem product_injective : Function.Injective (product (R := R)) := by
  intro a b heq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff (R := R) (n+1)) heq
    rw [coeff_product_succ, coeff_product_succ, prefix_congr ih] at h
    exact sub_right_inj.mp h

/-- Euler exponents obtained successively from Taylor coefficients. -/
def exponents (f : PowerSeries R) (n : ℕ) : R :=
  coeff (n+1) (partialProduct (fun j => if _h : j < n then exponents f j else 0) n) - coeff (n+1) f
termination_by n

theorem exponents_eq (f : PowerSeries R) (n : ℕ) :
    exponents f n = coeff (n+1) (partialProduct (exponents f) n) - coeff (n+1) f := by
  conv_lhs => rw [exponents]
  rw [prefix_congr (b := exponents f) (fun j hj => by simp [hj])]

theorem product_exponents (f : PowerSeries R) (hf : constantCoeff f = 1) :
    product (exponents f) = f := by
  ext n
  cases n with
  | zero => simpa using hf.symm
  | succ n => rw [coeff_product_succ, exponents_eq, sub_sub_cancel]

theorem exponents_product (e : ℕ → R) : exponents (product e) = e :=
  product_injective (product_exponents _ (constantCoeff_product e))

theorem exponents_mul (f g : PowerSeries R) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : exponents (f*g) = exponents f + exponents g := by
  have h := product_add (exponents f) (exponents g)
  rw [product_exponents f hf, product_exponents g hg] at h
  rw [← h, exponents_product]
  rfl

/-- A normalized series has a normalized `m`th root precisely when all of its
Euler exponents are multiples of `m` in the coefficient ring. -/
theorem normalized_root_iff (f : PowerSeries R) (hf : constantCoeff f = 1) (m : ℕ) :
    (∃ g : PowerSeries R, constantCoeff g = 1 ∧ g^m = f) ↔
      ∀ i, (m : R) ∣ exponents f i := by
  constructor
  · rintro ⟨g,hg,rfl⟩ i
    refine ⟨exponents g i, ?_⟩
    have h := product_nsmul (exponents g) m
    rw [product_exponents g hg] at h
    rw [← h, exponents_product, nsmul_eq_mul]
  · intro h
    choose a ha using h
    refine ⟨product a, constantCoeff_product _, ?_⟩
    rw [← product_nsmul, ← product_exponents f hf]
    congr 1
    funext i
    rw [ha, nsmul_eq_mul]

/-- Over the p-adic integers, vanishing mod `p` of every Euler exponent
characterizes normalized `p`th powers. -/
theorem padic_normalized_root_iff (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p])
    (hf : constantCoeff f = 1) :
    (∃ g : PowerSeries ℤ_[p], constantCoeff g = 1 ∧ g^p = f) ↔
      ∀ i, PadicInt.toZMod (exponents f i) = 0 := by
  rw [normalized_root_iff f hf]
  apply forall_congr'
  intro i
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

omit [BinomialRing R] in
/-- When the exponent is a unit, a compositional inverse of `(1+X)^m-1`
gives a normalized root over any commutative ring, including ramified local rings. -/
theorem normalized_root_of_isUnit (f : PowerSeries R) (hf : constantCoeff f = 1)
    (m : ℕ) (hm : IsUnit (m : R)) :
    ∃ g : PowerSeries R, constantCoeff g = 1 ∧ g^m = f := by
  let P : PowerSeries R := (1+X)^m - 1
  have hP : constantCoeff P = 0 := by simp [P]
  have hlin : IsUnit (coeff 1 P) := by simpa [P, coeff_one_pow] using hm
  let Q := P.substInvOfIsUnit hlin
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hlin
  have hQ0 : constantCoeff Q = 0 := constantCoeff_substInvOfIsUnit P hlin
  have huni : (1+Q)^m - 1 = X := by
    have eqv := subst_substInvOfIsUnit_right P hP hlin
    change subst Q ((1+X)^m - 1) = X at eqv
    simpa [← coe_substAlgHom hQ, substAlgHom_X] using eqv
  have hf0 : constantCoeff (f-1) = 0 := by simp [hf]
  have hsub : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' hf0
  let A := substAlgHom (R := R) hsub
  refine ⟨1 + A Q, ?_, ?_⟩
  · have hzero : constantCoeff (A Q) = 0 := by
      change constantCoeff (substAlgHom hsub Q) = 0
      rw [coe_substAlgHom, constantCoeff.eq_def]
      exact constantCoeff_subst_eq_zero hf0 Q hQ0
    simp [hzero]
  · have h := congrArg A huni
    change A ((1+Q)^m - 1) = A X at h
    simp [A, substAlgHom_X] at h
    exact h

/-- In characteristic zero the normalized root, when it exists, is unique. -/
theorem normalized_root_unique [IsDomain R] [CharZero R] (m : ℕ) (hm : m ≠ 0)
    {f g : PowerSeries R} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hpow : f^m = g^m) : f = g := by
  have hprod : product (fun i => m • exponents f i) = product (fun i => m • exponents g i) := by
    rw [product_nsmul, product_nsmul, product_exponents f hf, product_exponents g hg, hpow]
  have he : exponents f = exponents g := by
    funext i
    have h := congrFun (product_injective hprod) i
    simpa [nsmul_eq_mul, Nat.cast_ne_zero.mpr hm] using h
  rw [← product_exponents f hf, ← product_exponents g hg, he]

private theorem coeff_product_off_multiples {r : ℕ} (e : ℕ → R)
    (he : ∀ i, ¬ r ∣ i+1 → e i = 0) :
    ∀ n, ¬ r ∣ n → coeff n (product e) = 0 := by
  have hprefix (k : ℕ) : ∀ n, ¬ r ∣ n → coeff n (partialProduct e k) = 0 := by
    induction k with
    | zero =>
      intro n hn
      simp [partialProduct, coeff_one, show n ≠ 0 from fun h => hn (h ▸ dvd_zero _)]
    | succ k ih =>
      intro n hn
      rw [prefix_succ, coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a, b⟩ hab
      have hab' : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases ha : r ∣ a
      · have hb : ¬ r ∣ b := fun h => hn (hab' ▸ dvd_add ha h)
        by_cases hk : r ∣ k+1
        · have hbk : ¬ k+1 ∣ b := fun h => hb (hk.trans h)
          rw [factor, coeff_expand_of_not_dvd _ _ _ hbk, mul_zero]
        · simp [he k hk, coeff_one, show b ≠ 0 from fun h => hb (h ▸ dvd_zero _)]
      · simp [ih a ha]
  intro n hn
  rw [← coeff_prefix_stable e (le_refl n)]
  exact hprefix n n hn

/-- Formal support descent from the local root lemma: vanishing of the pattern
outside multiples of `r` gives `f(X) = V(X^r) H(X)^p` with normalized integral
series. This works for every positive `r`, including `r = p`. -/
theorem padic_factor_of_supported_pattern (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0)
    (f : PowerSeries ℤ_[p]) (hf : constantCoeff f = 1)
    (h : ∀ i, ¬ r ∣ i+1 → PadicInt.toZMod (exponents f i) = 0) :
    ∃ V H : PowerSeries ℤ_[p], constantCoeff V = 1 ∧ constantCoeff H = 1 ∧
      f = expand r hr V * H^p := by
  classical
  let a : ℕ → ℤ_[p] := fun i => if r ∣ i+1 then exponents f i else 0
  let b : ℕ → ℤ_[p] := fun i => if r ∣ i+1 then 0 else exponents f i
  have hab : (fun i => a i + b i) = exponents f := by
    funext i
    by_cases hi : r ∣ i+1 <;> simp [hi, a, b]
  have hpow : ∀ i, PadicInt.toZMod (exponents (product b) i) = 0 := by
    intro i
    rw [exponents_product]
    by_cases hi : r ∣ i+1 <;> simp [b, hi, h]
  obtain ⟨H, hH, hHp⟩ := (padic_normalized_root_iff p (product b) (constantCoeff_product _)).mpr hpow
  let V : PowerSeries ℤ_[p] := mk fun n => coeff (r*n) (product a)
  have hV : constantCoeff V = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V]
  have hVa : expand r hr V = product a := by
    ext n
    by_cases hn : r ∣ n
    · obtain ⟨k,rfl⟩ := hn
      simp [V]
    · rw [coeff_expand_of_not_dvd _ _ _ hn,
        coeff_product_off_multiples a (fun i hi => by simp [a, hi]) n hn]
  exact ⟨V, H, hV, hH, by rw [hVa, hHp, ← product_add, hab, product_exponents f hf]⟩

/-- The root is a genuine unit of the power series ring, including for `p = 2,3`. -/
theorem padic_unit_root (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p])
    (hf : constantCoeff f = 1) (h : ∀ i, PadicInt.toZMod (exponents f i) = 0) :
    ∃ u : (PowerSeries ℤ_[p])ˣ, constantCoeff (u : PowerSeries ℤ_[p]) = 1 ∧
      (u : PowerSeries ℤ_[p]) ^ p = f := by
  obtain ⟨g, hg, hpow⟩ := (padic_normalized_root_iff p f hf).mpr h
  obtain ⟨u, rfl⟩ := isUnit_iff_constantCoeff.mpr (hg ▸ isUnit_one)
  exact ⟨u, hg, hpow⟩

/-- The manuscript indexes the exponent of `1-X^n` by the positive integer `n`.
We extend this pattern to `n = 0` by zero. -/
def pattern (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p]) : ℕ → ZMod p
  | 0 => 0
  | n+1 => PadicInt.toZMod (exponents f n)

theorem pattern_mul (p : ℕ) [Fact p.Prime] (f g : PowerSeries ℤ_[p])
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    pattern p (f*g) = pattern p f + pattern p g := by
  funext n
  cases n <;> simp [pattern, exponents_mul f g hf hg]

theorem padic_root_iff_pattern_zero (p : ℕ) [Fact p.Prime] (f : PowerSeries ℤ_[p])
    (hf : constantCoeff f = 1) :
    (∃ g : PowerSeries ℤ_[p], constantCoeff g = 1 ∧ g^p = f) ↔ pattern p f = 0 := by
  rw [padic_normalized_root_iff p f hf]
  constructor
  · intro h
    funext n
    cases n <;> simp [pattern, h]
  · intro h i
    exact congrFun h (i+1)

end OggCES.J0.EulerRoot
