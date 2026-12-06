import OggCES.PoleClearing
import OggCES.RationalTranslation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Cyclotomic Fourier coefficients of the translated clearing form -/

section
noncomputable section

namespace OggCES.J0.RationalTranslation

open Function UpperHalfPlane ModularForm NumberField TraceCongruence CongruenceSubgroup
open scoped MatrixGroups

def phase (r : ℕ) : ℂ := Periodic.qParam 1 ((r : ℝ)⁻¹ : ℝ)

theorem phase_primitive {r : ℕ} (hr : 0 < r) : IsPrimitiveRoot (phase r) r := by
  simpa [phase, Periodic.qParam, div_eq_mul_inv] using Complex.isPrimitiveRoot_exp r hr.ne'

/-- If the coefficient field already contains the translation factor, the new
coefficients are in its ring of integers. -/
theorem integral_expansion_translate {K : Type*} [Field K] [NumberField K]
    (ι : K →ₐ[ℚ] ℂ) {r : ℕ} {f : ℍ → ℂ} (a : ℕ → 𝓞 K) (ζ : 𝓞 K)
    (hζ : ι (ζ : K) = phase r) (hf : Expansion 1 (fun n ↦ ι (a n)) f) :
    Expansion 1 (fun n ↦ ι ((ζ ^ n * a n : 𝓞 K) : K)) (translate r f) := by
  simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow, hζ, phase, Nat.cast_one,
    mul_comm] using expansion_translate (r := r) hf

/-- Analytic Cauchy multiplication, with coefficients computed in the given ring. -/
theorem expansion_mul {A : Type*} [CommRing A] (ι : A →+* ℂ) {h : ℕ}
    (a b : ℕ → A) {f g : ℍ → ℂ}
    (hf : Expansion h (fun n ↦ ι (a n)) f) (hg : Expansion h (fun n ↦ ι (b n)) g) :
    Expansion h (fun n ↦ ι (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2)) (f * g) := by
  intro z
  let q := Periodic.qParam (h : ℝ) z
  let u (n : ℕ) := ι (a n) * q ^ n
  let v (n : ℕ) := ι (b n) * q ^ n
  have hu : HasSum u (f z) := hf z
  have hv : HasSum v (g z) := hg z
  have su := hu.summable.norm
  have sv := hv.summable.norm
  have sum := (summable_sum_mul_antidiagonal_of_summable_norm' su hu.summable sv hv.summable).hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm su sv, hu.tsum_eq, hv.tsum_eq] at sum
  have terms : (fun n ↦ ι (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2) * q ^ n) =
      fun n ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * v p.2 := by
    funext n
    change ι (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2) * q ^ n = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    dsimp [u, v, q]
    ring
  change HasSum _ (f z * g z)
  rw [terms]
  exact sum


def fullFormAt {k : ℤ} (f : ModularForm 𝒮ℒ k) (n : ℕ) : ModularForm (Gamma n) k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, _, rfl⟩
    exact f.slash_action_eq' _ ⟨g, rfl⟩
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono (by rintro _ ⟨g, _, rfl⟩; exact ⟨g, rfl⟩))

/-- The product of two same-weight level-one forms, with the second translated
by `1/r`, is a bundled modular form at level `r²`. -/
def translatedProduct {k : ℤ} {r : ℕ} (hr : 0 < r) (f g : ModularForm 𝒮ℒ k) :
    ModularForm (Gamma (r^2)) (k+k) :=
  (fullFormAt f (r^2)).mul
    ((translatedModularForm (M := 1) one_pos hr g fun t _ ↦ g.slash_action_eq' _ ⟨t, rfl⟩).mcast
      rfl (by rw [one_mul]))

/-- Evaluation of the bundled product, including both nonvanishing discriminant factors. -/
theorem translatedClearingForm_apply {r : ℕ} (hr : 0 < r) (P : Polynomial ℤ) (z : ℍ) :
    translatedProduct hr (PoleClearing.clearingForm P) (PoleClearing.clearingForm P) z =
      (1728 * discriminant z)^P.natDegree * (1728 * discriminant ((r : ℝ)⁻¹ +ᵥ z))^P.natDegree *
        clearingFunction r P z := by
  change PoleClearing.clearingForm P z * PoleClearing.clearingForm P ((r : ℝ)⁻¹ +ᵥ z) = _
  simp only [PoleClearing.clearingForm_apply, PoleClearing.denominator_eq, clearingFunction,
    Pi.mul_apply, translate]
  ring

/-- For an actual clearing form, construct the integral cyclotomic Fourier expansion
and its explicit principal level together. All coefficients lie in ℤ[ζᵣ]. -/
theorem translatedClearingForm_integral {r : ℕ} (hr : 0 < r) (P : Polynomial ℤ) :
    let f := PoleClearing.clearingForm P
    let F := translatedProduct hr f f
    (∀ g ∈ Gamma (r^2), (F : ℍ → ℂ) ∣[((P.natDegree : ℤ)*12) + P.natDegree*12] g = F) ∧
      ∃ c : ℕ → Algebra.adjoin ℤ ({phase r} : Set ℂ), (∀ n, IsIntegral ℤ (c n : ℂ)) ∧
        Expansion 1 (fun n ↦ (c n : ℂ)) F := by
  dsimp only
  refine ⟨fun g hg ↦ (translatedProduct hr _ _).slash_action_eq' _ ⟨g, hg, rfl⟩, ?_⟩
  let f := PoleClearing.clearingForm P
  obtain ⟨S, hS⟩ := PoleClearing.clearingForm_integral P
  let B := Algebra.adjoin ℤ ({phase r} : Set ℂ)
  let ζ : B := ⟨phase r, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let a (n : ℕ) : B := (S.coeff n : ℤ)
  let b (n : ℕ) : B := a n * ζ ^ n
  have expf : Expansion 1 (fun n ↦ (a n : ℂ)) f := by
    have e := expansion_of_qExpansion (h := 1) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (by simp))
      f.holo' (ModularFormClass.bdd_at_infty f)
    simpa [f, a, ← hS] using e
  have expg : Expansion 1 (fun n ↦ (b n : ℂ)) (translate r f) := by
    simpa only [b, Subalgebra.coe_mul, Subalgebra.coe_pow, ζ, phase, Nat.cast_one]
      using expansion_translate (r := r) expf
  let c (n : ℕ) := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2
  have integral : B ≤ integralClosure ℤ ℂ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((phase_primitive hr).isIntegral hr))
  exact ⟨c, fun n ↦ integral (c n).property, expansion_mul B.val.toRingHom a b expf expg⟩

end OggCES.J0.RationalTranslation
