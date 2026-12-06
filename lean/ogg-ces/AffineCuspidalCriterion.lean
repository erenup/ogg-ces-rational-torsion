/-
SPDX-License-Identifier: Apache-2.0
-/
import RationalTorsionClasses
import RationalCuspidal
import Mathlib.GroupTheory.Torsion

/-!
# Rational cuspidal classes and modular functions on the affine curve

A Galois-fixed degree-zero divisor represents a rational cuspidal class exactly
when its orders away from the poles of j are cut out by one rational function.
This identifies the input of Theorem C(i) on the modular function field that
defines the Jacobian used in the good-reduction theorems.
-/

noncomputable section

namespace ModularCurve.Cuspidal

open AlgebraicCurve

variable (N : ℕ) [NeZero N]

local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀
local notation "D₀" => Divisor.degZero (K := Qbar) (F := Fbar)

private theorem exists_fixed_principal_divisor {f : F₀} (hf : f ≠ 0) :
    ∃ B : D₀, Pic0.mk B = 0 ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • B.val = B.val) ∧
      ∀ v : Place Qbar Fbar, B.val v = v.ord (ι f) := by
  let := hasPrincipalDivisors_modularFunctionFieldBar_unconditional N
  have hι : ι f ≠ 0 := (map_ne_zero _).mpr hf
  obtain ⟨C, hC, deg⟩ := HasPrincipalDivisors.exists_divisor (K := Qbar) (ι f) hι
  let B : D₀ := ⟨C, deg⟩
  refine ⟨B, (QuotientAddGroup.eq_zero_iff _).mpr ?_, ?_, hC⟩
  · exact ⟨ι f, hι, hC⟩
  · intro σ
    let s := arithmeticGalois F₀ σ
    have ffix : s • ι f = ι f := (mem_range_rationalFunctionHom_iff _ _).mp ⟨f, rfl⟩ σ
    apply Finsupp.ext
    intro v
    change (s • C) v = C v
    rw [SemilinearAut.divisor_smul_apply, hC, hC]
    have e := SemilinearAut.ord_smul s (s⁻¹ • v) (ι f)
    rw [smul_inv_smul, ffix] at e
    exact e.symm

/-- Rational cuspidality of a fixed divisor class is equivalent to principality
of its restriction to the affine modular curve over the rational field. -/
theorem mem_rationalClasses_iff_affine_orders (x : rationalPoints N) (D : D₀)
    (fixed : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val)
    (rep : Pic0.mk D = x.val) :
    x ∈ rationalClasses N ↔ ∃ f : F₀, f ≠ 0 ∧ ∀ v : Place Qbar Fbar,
      0 ≤ v.ord (CharPModel.jBar N) → D.val v = v.ord (ι f) := by
  constructor
  · rintro ⟨E, ⟨cusps, invariant⟩, hE⟩
    have e : Pic0.mk D = Pic0.mk E := rep.trans hE.symm
    have principal : Divisor.IsPrincipal (D.val - E.val) :=
      (QuotientAddGroup.eq_iff_sub_mem).mp e
    obtain ⟨f, hf, orders⟩ := exists_rational_function_of_fixed_principal N _ principal
      (fun σ => by rw [smul_sub, fixed σ, invariant σ])
    refine ⟨f, hf, fun v hv => ?_⟩
    simpa only [Finsupp.sub_apply, cusps v hv, sub_zero] using orders v
  · rintro ⟨f, hf, orders⟩
    obtain ⟨B, hB, invariant, hdiv⟩ := exists_fixed_principal_divisor N hf
    refine ⟨D - B, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      change D.val v - B.val v = 0
      rw [orders v hv, hdiv, sub_self]
    · intro σ
      change _ • (D.val - B.val) = D.val - B.val
      rw [smul_sub, fixed σ, invariant σ]
    · change (QuotientAddGroup.mk' _) (D - B) = x.val
      rw [map_sub, show (QuotientAddGroup.mk' _) B = 0 from hB, sub_zero]
      exact rep

/-- The function statement on the actual field of the modular curve. A rational
modular unit is characterized by zero order at every geometric place away from
the poles of j. Rational constants are included among the units. -/
def AffineUnitFactorization (n : ℕ) : Prop :=
  ∀ f : F₀, f ≠ 0 →
    (∀ v : Place Qbar Fbar, 0 ≤ v.ord (CharPModel.jBar N) → (n : ℤ) ∣ v.ord (ι f)) →
      ∃ u g : F₀, u ≠ 0 ∧ g ≠ 0 ∧ f = u * g ^ n ∧
        ∀ v : Place Qbar Fbar, 0 ≤ v.ord (CharPModel.jBar N) → v.ord (ι u) = 0

/-- Factorization to exponent n saturates the rational cuspidal classes
inside the Galois-fixed points of the actual modular Jacobian. -/
theorem rationalClasses_saturated_of_affine_factorization {n : ℕ} (hn : 0 < n)
    (factor : AffineUnitFactorization N n) (x : rationalPoints N)
    (multiple : n • x ∈ rationalClasses N) : x ∈ rationalClasses N := by
  obtain ⟨D, inv, rep⟩ := exists_fixed_divisor_representative_of_fixed_class N ⊤ x.val
    (fun σ _ => x.property σ)
  have fixed (σ : Gal(Qbar/ℚ)) := inv σ (Subgroup.mem_top σ)
  have rep' : Pic0.mk (n • D) = (n • x).val := by
    change (QuotientAddGroup.mk' _) (n • D) = n • x.val
    rw [map_nsmul, show (QuotientAddGroup.mk' _) D = x.val from rep]
  obtain ⟨f, hf, hdiv⟩ := (mem_rationalClasses_iff_affine_orders N (n • x) (n • D)
    (fun σ => by change _ • (n • D.val) = n • D.val; rw [smul_comm, fixed σ]) rep').mp multiple
  have eq (v : Place Qbar Fbar) (hv : 0 ≤ v.ord (CharPModel.jBar N)) :
      v.ord (ι f) = (n : ℤ) * D.val v := by
    have h := (hdiv v hv).symm
    change v.ord (ι f) = (n • D.val) v at h
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using h
  obtain ⟨u, g, hu, hg, hfg, unit⟩ := factor f hf (fun v hv => ⟨D.val v, eq v hv⟩)
  apply (mem_rationalClasses_iff_affine_orders N x D fixed rep).mpr
  refine ⟨g, hg, fun v hv => ?_⟩
  have pow_ord : v.ord ((ι g) ^ n) = (n : ℤ) * v.ord (ι g) := by
    simpa only [zpow_natCast] using v.ord_zpow (ι g) (n : ℤ)
  have h := (eq v hv).symm
  rw [hfg, map_mul, map_pow, v.ord_mul ((map_ne_zero _).mpr hu)
    (pow_ne_zero _ ((map_ne_zero _).mpr hg)), unit v hv, zero_add, pow_ord] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

/-- Both equalities of Theorem A on the primary component follow on this
Jacobian from the affine factorization at one exponent at this same level. -/
theorem three_primary_of_affine_factorization {ℓ : ℕ} (hℓ : 0 < ℓ)
    (factor : AffineUnitFactorization N ℓ) :
    let J := rationalPoints N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricClasses N ⊓ P ∧
      geometricClasses N ⊓ P = rationalClasses N ⊓ P := by
  let J := rationalPoints N
  let P := AddCommGroup.primaryComponent J ℓ
  have from_power (a : ℕ) (x : J) (h : ℓ ^ a • x ∈ rationalClasses N) :
      x ∈ rationalClasses N := by
    induction a generalizing x with
    | zero => simpa only [pow_zero, one_smul] using h
    | succ a ih =>
      apply rationalClasses_saturated_of_affine_factorization N hℓ factor
      apply ih
      rwa [← mul_smul, ← pow_succ]
  have rat : P ≤ rationalClasses N := by
    rintro x ⟨a, ha⟩
    exact from_power a x (ha ▸ (rationalClasses N).zero_mem)
  have geom : rationalClasses N ≤ geometricClasses N := by
    rintro x ⟨D, hD, rep⟩
    exact ⟨D, hD.1, rep⟩
  have tors : P ≤ AddCommGroup.torsion J := by
    rintro x ⟨a, ha⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ ^ a, pow_pos hℓ a, ha⟩
  change AddCommGroup.torsion J ⊓ P = geometricClasses N ⊓ P ∧
    geometricClasses N ⊓ P = rationalClasses N ⊓ P
  rw [inf_eq_right.mpr tors, inf_eq_right.mpr (rat.trans geom), inf_eq_right.mpr rat]
  exact ⟨rfl, rfl⟩

#print axioms mem_rationalClasses_iff_affine_orders
#print axioms rationalClasses_saturated_of_affine_factorization
#print axioms three_primary_of_affine_factorization

end ModularCurve.Cuspidal
