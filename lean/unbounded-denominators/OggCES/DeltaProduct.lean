module

public import OggCES.J0
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Analytic eta products at level Γ₀(N)

We construct the actual complex eta quotient furnished by the exponents in
Lemma E(a) of `paper/sec_l5.tex`. On the upper half plane it is holomorphic, nonvanishing
and invariant under Γ₀(N). The proof uses Δ = η²⁴ and the level-one
transformation law of Δ. The subsequent modules `EtaCusps` and `EtaCoefficients` compute
the orders at all cusps and the integral normalized series at infinity.
-/

@[expose] public section

noncomputable section

namespace OggCES.J0

open scoped MatrixGroups BigOperators Manifold
open UpperHalfPlane

/-- The eta quotient as a complex function of the upper half plane. -/
def etaProduct (N : ℕ) (r : ℕ → ℤ) (z : ℍ) : ℂ :=
  ∏ d ∈ N.divisors, ModularForm.eta ((d : ℂ) * z) ^ r d

private def dilate (d : ℕ) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨(d : ℂ) * z, by
    simpa [Complex.mul_im] using mul_pos (show (0 : ℝ) < d by exact_mod_cast hd) z.im_pos⟩

private theorem delta_transform (g : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (g • z) =
      ((g 1 0 : ℂ) * z + g 1 1) ^ (12 : ℤ) * ModularForm.discriminant z := by
  apply (ModularForm.slash_action_eq'_iff _ _ _ _).mp
  exact congrFun (SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
    ModularForm.discriminant_T_invariant g) z

/-- For d ∣ N the form Δ(dz) transforms with the same weight-twelve
factor as Δ(z) under Γ₀(N). -/
private theorem dilated_delta_transform (N d : ℕ) (hd : 0 < d) (hdN : d ∣ N)
    (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    ModularForm.discriminant (dilate d hd (g • z)) =
      ((g 1 0 : ℂ) * z + g 1 1) ^ (12 : ℤ) * ModularForm.discriminant (dilate d hd z) := by
  have hN : (N : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp hg)
  obtain ⟨k, hk⟩ := (show (d : ℤ) ∣ g 1 0 from (Int.natCast_dvd_natCast.mpr hdN).trans hN)
  let h : SL(2, ℤ) := ⟨!![g 0 0, (d : ℤ) * g 0 1; k, g 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet := g.property
    rw [Matrix.det_fin_two, hk] at hdet
    linear_combination hdet⟩
  have hden : ((k : ℂ) * ((d : ℂ) * z) + g 1 1) = (g 1 0 : ℂ) * z + g 1 1 := by
    rw [hk]
    push_cast
    ring
  have hconj : h • dilate d hd z = dilate d hd (g • z) := by
    apply UpperHalfPlane.ext
    change ((h • dilate d hd z : ℍ) : ℂ) = (d : ℂ) * ((g • z : ℍ) : ℂ)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [dilate, h, hden]
    ring
  rw [← hconj, delta_transform]
  change ((k : ℂ) * ((d : ℂ) * z) + g 1 1) ^ _ * _ = _
  rw [hden]

theorem etaProduct_ne_zero (N : ℕ) (r : ℕ → ℤ) (z : ℍ) : etaProduct N r z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  exact zpow_ne_zero _ (ModularForm.eta_ne_zero (dilate d (Nat.pos_of_mem_divisors hd) z).im_pos)

/-- Negative exponents cause no poles in the upper half plane, since η
does not vanish there. -/
theorem etaProduct_holomorphic (N : ℕ) (r : ℕ → ℤ) : MDiff (etaProduct N r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let F : ℂ → ℂ := fun w => ∏ d ∈ N.divisors, ModularForm.eta ((d : ℂ) * w) ^ r d
  have hF : DifferentiableOn ℂ F {w : ℂ | 0 < w.im} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_finsetProd
    intro d hd
    have hpos : 0 < ((d : ℂ) * w).im :=
      (dilate d (Nat.pos_of_mem_divisors hd) ⟨w, hw⟩).im_pos
    have hmul : DifferentiableAt ℂ (fun t : ℂ => (d : ℂ) * t) w := by fun_prop
    have h₁ : DifferentiableAt ℂ (fun t : ℂ => ModularForm.eta ((d : ℂ) * t)) w :=
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hpos).comp w hmul
    exact h₁.zpow (Or.inl (ModularForm.eta_ne_zero hpos))
  apply hF.congr
  intro w hw
  simp [F, etaProduct, ofComplex_apply_of_im_pos hw]

private theorem prod_const_zpow (s : Finset ℕ) (a : ℕ → ℤ) (c : ℂ) (hc : c ≠ 0) :
    (∏ d ∈ s, c ^ a d) = c ^ (∑ d ∈ s, a d) := by
  induction s using Finset.induction with
  | empty => simp
  | insert d s hd ih => simp [hd, ih, zpow_add₀ hc]

/-- A weight-zero eta quotient with every exponent divisible by 24 is
invariant under Γ₀(N). -/
theorem etaProduct_invariant (N : ℕ) (r : ℕ → ℤ)
    (hweight : ∑ d ∈ N.divisors, r d = 0) (h24 : ∀ d, (24 : ℤ) ∣ r d)
    (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 N) (z : ℍ) :
    etaProduct N r (g • z) = etaProduct N r z := by
  choose a ha using h24
  have hsum : ∑ d ∈ N.divisors, a d = 0 := by
    simp only [ha, ← Finset.mul_sum] at hweight
    omega
  let c : ℂ := ((g 1 0 : ℂ) * z + g 1 1) ^ (12 : ℤ)
  have hcz : c ≠ 0 := by
    apply zpow_ne_zero
    exact UpperHalfPlane.denom_ne_zero g z
  have hterm (d : ℕ) (hd : d ∈ N.divisors) :
      ModularForm.eta ((d : ℂ) * (g • z : ℍ)) ^ r d =
        c ^ a d * ModularForm.eta ((d : ℂ) * z) ^ r d := by
    have hδ := dilated_delta_transform N d (Nat.pos_of_mem_divisors hd)
      (Nat.mem_divisors.mp hd).1 g hg z
    change ModularForm.eta ((d : ℂ) * (g • z : ℍ)) ^ (24 : ℕ) =
      c * ModularForm.eta ((d : ℂ) * z) ^ (24 : ℕ) at hδ
    rw [ha d, zpow_mul, zpow_mul]
    simpa [mul_zpow] using congrArg (fun t : ℂ => t ^ a d) hδ
  unfold etaProduct
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_const_zpow _ _ _ hcz, hsum]
  simp

/-- The analytic eta quotient and the arithmetic pattern produced by the
same exponents. The pattern here is the divisor sum of Euler exponents. -/
theorem exists_invariant_etaProduct (N ℓ : ℕ) (hN : 0 < N)
    (hp : ℓ.Prime) (hℓ : 5 ≤ ℓ) (ε : ℕ → ZMod ℓ) (hε : ε N = 0) :
    ∃ r : ℕ → ℤ, LigozatConditions N r ∧
      (∀ n, ((etaExponent N r n : ℤ) : ZMod ℓ) = ε (n.gcd N)) ∧
      MDiff (etaProduct N r) ∧ (∀ z : ℍ, etaProduct N r z ≠ 0) ∧
      (∀ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma0 N → ∀ z : ℍ,
        etaProduct N r (g • z) = etaProduct N r z) := by
  obtain ⟨r, conditions, h24, pattern⟩ := etaExponents_realize_gcd_pattern N ℓ hN hp hℓ ε hε
  exact ⟨r, conditions, pattern, etaProduct_holomorphic N r, etaProduct_ne_zero N r,
    etaProduct_invariant N r conditions.weight_zero h24⟩

end OggCES.J0
