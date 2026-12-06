import OggCES.DyadicUnitGluing
import OggCES.DyadicCurveSections
import OggCES.DyadicChartNormalization

/-! # Adjusting all the local Kummer units by one dyadic scalar -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace ModularCurve.IgusaScheme
open JZeroNeronObjectAtP OggCES.DyadicPicard

/-- Square transition functions which reduce to the identity modulo two give
one base unit for the entire modular curve modulo four. -/
theorem exists_mod_four_scalar_of_local_square_units (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    {ι : Type*} (U : ι → (modFourCurve N).Opens) (cover : (⨆ i, U i) = ⊤)
    (u : ∀ i, (Γ(modFourCurve N,U i))ˣ)
    (transitions : ∀ i j, ∃ a : Γ(modFourCurve N,U i ⊓ U j),
      restrictSection inf_le_left (u i : Γ(modFourCurve N,U i)) =
        (1+2*a)^2 * restrictSection inf_le_right (u j : Γ(modFourCurve N,U j))) :
    ∃ c : (baseRing 2)ˣ, ∀ i,
      restrictSection (X := modFourCurve N) (le_top : U i ≤ ⊤) (modFourScalar N c) = (u i).val := by
  have inIdeal : (4 : baseRing 2) ∈ modFourIdeal := Ideal.mem_span_singleton_self _
  have h4 : (4 : modFourRing) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr inIdeal
    simpa only [map_ofNat] using h
  let e := ((Scheme.ΓSpecIso (CommRingCat.of modFourRing)).inv ≫ (modFourCurveMap N).appTop).hom
  have zero : (4 : Γ(modFourCurve N,⊤)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg e h4
  obtain ⟨v,hv⟩ := glue_square_units U cover zero u transitions
  obtain ⟨c,hc⟩ := modFour_global_unit_lifts N hN v
  refine ⟨c,fun i ↦ ?_⟩
  let ρ := restrictSection (X := modFourCurve N) (le_top : U i ≤ ⊤)
  exact congrArg Units.val ((congrArg (Units.map ρ.toMonoidHom) hc).trans (hv i))

end ModularCurve.IgusaScheme

namespace OggCES.DyadicEtaleChart

/-- After dividing two units equal modulo four, the quotient has precisely
the form required by the integral dyadic chart. -/
theorem unit_ratio_of_eq_mod_four {R : Type*} [CommRing R] (c u : Rˣ)
    (same : Ideal.Quotient.mk (Ideal.span {(4:R)}) (u:R) = Ideal.Quotient.mk _ (c:R)) :
    ∃ w : R, (1+4*w : R) = (c⁻¹ * u : Rˣ).val := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp same)
  refine ⟨(c⁻¹ : Rˣ).val * a, ?_⟩
  have hd : (u:R) = (c:R) + 4*a := by
    rw [← ha]
    ring
  change 1+4*((c⁻¹ : Rˣ).val*a) = (c⁻¹ : Rˣ).val*(u:R)
  rw [hd, mul_add, c.inv_mul]
  ring

/-- A common scalar modulo four produces a finite étale integral closure
even when the original meromorphic representative has a zero or a pole. -/
theorem normalization_after_scalar_adjustment {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (g h : K) (hh : h ≠ 0) (c u : Rˣ)
    (same : Ideal.Quotient.mk (Ideal.span {(4:R)}) (u:R) = Ideal.Quotient.mk _ (c:R))
    (eqn : g = h^2 * algebraMap R K u) :
    let a := algebraMap R K (c⁻¹ : Rˣ).val * g
    let S := integralClosure R (AdjoinRoot (Polynomial.X^2 - Polynomial.C a : Polynomial K))
    Algebra.Etale R S ∧ Module.Finite R S ∧ Module.finrank R S = 2 := by
  obtain ⟨w,hw⟩ := unit_ratio_of_eq_mod_four c u same
  have unit : IsUnit (1+4*w) := hw ▸ (c⁻¹*u).isUnit
  have he : algebraMap R K (c⁻¹ : Rˣ).val*g = h^2 * algebraMap R K (1+4*w) := by
    rw [hw, Units.val_mul, map_mul, eqn]
    ring
  obtain ⟨et,fin,rk,_⟩ := kummer_normalization _ h hh w unit he
  exact ⟨et,fin,rk⟩

end OggCES.DyadicEtaleChart

