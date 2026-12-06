module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.NumberTheory.FunctionField

/-! A normalized disc valuation centered on a Dedekind affine chart agrees
with the order at a unique closed point. A single function of order one
determines the normalization. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.DiscCenter

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero

private theorem below_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1 : ℤ) := by
  apply (lt_mul_exp_iff_le (exp_ne_zero (a := (-1 : ℤ)))).mp
  simpa [← exp_add] using h

/-- Equivalent integer-valued valuations that attain order one are equal. -/
theorem equal_normalized {K : Type*} [Field K] (w v : Valuation K ℤᵐ⁰)
    (eqv : w.IsEquiv v) (t π : K) (ht : w t = exp (-1 : ℤ)) (hπ : v π = exp (-1 : ℤ)) :
    w = v := by
  have neg : exp (-1 : ℤ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have vt : v t < 1 := eqv.lt_one_iff_lt_one.mp (ht ▸ neg)
  have wπ : w π < 1 := eqv.lt_one_iff_lt_one.mpr (hπ ▸ neg)
  have p : w π = exp (-1 : ℤ) := le_antisymm (below_one wπ) (by
    rw [← ht]
    exact (eqv t π).mpr (hπ ▸ below_one vt))
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have nz : v x ≠ 0 := (map_ne_zero v).mpr hx
  let i := -log (v x)
  have e : v (π^i) = v x := by simp [i,hπ,exp_log nz]
  calc
    w x = w (π^i) := le_antisymm ((eqv _ _).mpr e.ge) ((eqv _ _).mpr e.le)
    _ = v (π^i) := by simp [p,hπ]
    _ = v x := e

/-- If w is bounded on the affine coordinate ring and some regular function
has w-order exactly one, w is the normalized valuation at a unique member of
the height-one spectrum. No ramification-index witness is required. -/
theorem existsUnique_center {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (w : Valuation K ℤᵐ⁰)
    (bounded : ∀ r : R, w (algebraMap R K r) ≤ 1)
    (t : R) (simple : w (algebraMap R K t) = exp (-1 : ℤ)) :
    ∃! p : HeightOneSpectrum R, w = p.valuation K := by
  let j := (algebraMap R K).codRestrict w.valuationSubring.toSubring bounded
  let I := (IsLocalRing.maximalIdeal w.valuationSubring).comap j
  have mem (u : R) : u ∈ I ↔ w (algebraMap R K u) < 1 := w.mem_maximalIdeal_iff
  have neg : exp (-1 : ℤ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have nt : t ≠ 0 := by
    rintro rfl
    simpa using simple.symm
  have ni : I ≠ ⊥ := fun h ↦ nt (Ideal.mem_bot.mp (h ▸ (mem t).mpr (simple ▸ neg)))
  let p : HeightOneSpectrum R := ⟨I, Ideal.comap_isPrime j _, ni⟩
  have lt_top : w.valuationSubring ≠ ⊤ := by
    intro h
    have hm : (algebraMap R K t)⁻¹ ∈ w.valuationSubring := h ▸ trivial
    change w (algebraMap R K t)⁻¹ ≤ 1 at hm
    rw [map_inv₀,simple] at hm
    exact (one_lt_inv_iff₀.mpr ⟨exp_pos,neg⟩).not_ge hm
  have inc : valuationSubringAtPrime K p ≤ w.valuationSubring := by
    intro x hx
    rw [valuationSubringAtPrime_eq_valuationSubring] at hx
    obtain ⟨a,d,hd⟩ := exists_primeCompl_mul_eq_of_integer p x hx
    have wd : w (algebraMap R K d.val) = 1 :=
      le_antisymm (bounded _) (le_of_not_gt (fun hd' ↦ d.property ((mem _).mpr hd')))
    have e := congrArg w hd
    rw [map_mul,wd,mul_one] at e
    change w x ≤ 1
    exact e ▸ bounded a
  have spec := ValuationSubring.eq_of_le_of_ne_top _ inc lt_top
  have same : w.IsEquiv (p.valuation K) := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (spec.symm.trans (valuationSubringAtPrime_eq_valuationSubring (K := K) p))
  obtain ⟨π,hπ⟩ := p.valuation_exists_uniformizer K
  have final := equal_normalized w (p.valuation K) same _ π simple hπ
  refine ⟨p,final,fun q hq ↦ ?_⟩
  apply eq_of_valuation_isEquiv_valuation (K := K)
  rw [← final, ← hq]

/-- Boundedness on an affine coordinate ring extends to its integral closure
in the function field. -/
theorem bounded_integral_closure {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (w : Valuation K ℤᵐ⁰) (bound : ∀ a : A, w (algebraMap A K a) ≤ 1)
    {x : K} (hx : IsIntegral A x) : w x ≤ 1 := by
  let j := (algebraMap A K).codRestrict w.valuationSubring.toSubring bound
  let _ : Algebra A w.valuationSubring := j.toAlgebra
  let _ : IsScalarTower A w.valuationSubring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (Valuation.valuationSubring.integers w).isIntegral_iff_v_le_one.mp (hx.tower_top (A := w.valuationSubring))

open Polynomial
open scoped Polynomial RatFunc

/-- The concrete affine normalization of the j-line. An order on its
function field which is bounded on constants and sees j−c with order one
has a unique closed center; its valuation agrees exactly with that center's
normalized order on every function. -/
theorem center_on_normalized_line (k K : Type*) [Field k] [Field K]
    [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
    [Algebra.IsSeparable k⟮X⟯ K] (w : Valuation K ℤᵐ⁰)
    (const_bound : ∀ a : k, w (algebraMap k[X] K (C a)) ≤ 1)
    (c : k) (simple : w (algebraMap k[X] K (X-C c)) = exp (-1 : ℤ)) :
    ∃! p : HeightOneSpectrum (FunctionField.ringOfIntegers k K), w = p.valuation K := by
  let j := algebraMap k[X] K
  have wx : w (j X) ≤ 1 := by
    have e : (X : k[X]) = (X-C c)+C c := by ring
    calc
      _ = w (j (X-C c)+j (C c)) := by rw [← map_add, ← e]
      _ ≤ _ := w.map_add _ _
      _ ≤ 1 := max_le (simple ▸ (by rw [← exp_zero]; exact exp_le_exp.mpr (by decide))) (const_bound c)
  have bound (p : k[X]) : w (j p) ≤ 1 := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => exact (map_add j a b ▸ w.map_add (j a) (j b)).trans (max_le ha hb)
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
      exact (mul_le_mul_of_nonneg_right (const_bound a) zero_le).trans (by simpa using pow_le_one₀ zero_le wx (n := n))
  let O := FunctionField.ringOfIntegers k K
  let t := algebraMap k[X] O (X - C c)
  apply existsUnique_center w (fun r : O ↦ bounded_integral_closure w bound
    ((IsIntegralClosure.isIntegral_iff (A := O)).mpr ⟨r,rfl⟩)) t
  exact simple

end OggCES.J0.DiscCenter
