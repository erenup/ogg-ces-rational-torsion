import OggCES.DyadicJShiftInterior
import OggCES.MeromorphicModularity
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

/-! # Local characters and orders at a fixed point of an involution -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane CongruenceFourier CongruenceSubgroup CubicCharacter
  ModularForm WithZero TraceCongruence
open scoped Topology MatrixGroups

private theorem trailing_difference {A : ℂ → ℂ} {z : ℂ}
    (hol : AnalyticAt ℂ A z) (nz : deriv A z ≠ 0) :
    meromorphicTrailingCoeffAt (fun w ↦ A w - A z) z = deriv A z := by
  obtain ⟨p,hp⟩ := hol
  have h : AnalyticAt ℂ (dslope A z) z := ⟨_,hp.has_fpower_series_dslope_fslope⟩
  rw [← dslope_same A z]
  apply h.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := 1)
  · rwa [dslope_same]
  · exact Eventually.of_forall fun w ↦ by simpa using (sub_smul_dslope A z w).symm

/-- A character of a meromorphic germ at a fixed point is the derivative
of the coordinate change raised to the integral order of the germ. -/
theorem multiplier_at_fixed_point {F A : ℂ → ℂ} {z c : ℂ}
    (hol : AnalyticAt ℂ A z) (fixed : A z = z) (dz : deriv A z ≠ 0)
    (mer : MeromorphicAt F z) (finite : meromorphicOrderAt F z ≠ ⊤)
    (equiv : F ∘ A =ᶠ[𝓝[≠] z] fun w ↦ c*F w) :
    c = (deriv A z)^(meromorphicOrderAt F z).untop₀ := by
  have nc : ¬ EventuallyConst A (𝓝 z) := by
    intro ec
    obtain ⟨k,eqn⟩ := eventuallyConst_iff_exists_eventuallyEq.mp ec
    exact dz (eqn.deriv_eq.trans (deriv_const _ _))
  have atA : MeromorphicAt F (A z) := fixed.symm ▸ mer
  have eqn := meromorphicTrailingCoeffAt_congr_nhdsNE equiv
  rw [atA.meromorphicTrailingCoeffAt_comp hol nc,
    (MeromorphicAt.const c z).meromorphicTrailingCoeffAt_fun_mul mer,
    meromorphicTrailingCoeffAt_const,trailing_difference hol dz,fixed,smul_eq_mul] at eqn
  exact mul_right_cancel₀ (mer.meromorphicTrailingCoeffAt_ne_zero finite) eqn.symm

/-- At a fixed point where the derivative is −1, the multiplier is precisely
the sign of the local order (the manuscript's elliptic-point lemma). -/
theorem involution_order_sign {F A : ℂ → ℂ} {z c : ℂ} (hol : AnalyticAt ℂ A z)
    (fixed : A z = z) (dz : deriv A z = -1) (mer : MeromorphicAt F z)
    (finite : meromorphicOrderAt F z ≠ ⊤)
    (equiv : F ∘ A =ᶠ[𝓝[≠] z] fun w ↦ c*F w) :
    c = (-1:ℂ)^(meromorphicOrderAt F z).untop₀ := by
  simpa only [dz] using multiplier_at_fixed_point hol fixed (dz ▸ neg_ne_zero.mpr one_ne_zero)
    mer finite equiv

/-- Fixed field elements have invariant punctured germs even for a
representative with arbitrary assigned values at its poles. -/
private theorem invariant_germ (i : TowerGenerator) (g : SL(2,ℤ)) (fixed : modularSlash g i.value = i.value)
    (z : ℍ) : (i.f ∘ ofComplex) ∘ meromorphicRootMobius g =ᶠ[𝓝[≠] (z:ℂ)] i.f ∘ ofComplex := by
  have eqn := congrArg (interiorGerm z) fixed
  rw [modularSlash_value,interiorGerm_generator,interiorGerm_generator] at eqn
  have germ := Germ.coe_eq.mp (congrArg Subtype.val eqn)
  simpa only [Function.comp_def,TowerGenerator.slash_f,SL_slash_apply,meromorphicRootMobius,
    ofComplex_apply,neg_zero,zpow_zero,mul_one] using germ

/-- Every rational function on the coarse level has even analytic order at
an elliptic fixed point whose derivative is −1. -/
theorem even_order_at_fixed_point {N : ℕ} (g : Gamma0 N) (z : ℍ) (fixz : g.val • z = z)
    (der : deriv (meromorphicRootMobius g.val) (z:ℂ) = -1) (x : IntegralFourier.jField N) (nz : x ≠ 0) :
    (2:ℤ) ∣ -log (towerValuation z (fieldEmbedding N x)) := by
  obtain ⟨i,ei⟩ := TowerGenerator.value_surjective (fieldEmbedding N x)
  have fixed : modularSlash g.val i.value = i.value := by
    rw [ei]
    exact (rationalFixedEmbedding N x).property g.val g.property
  have va := towerValuation_generator i z
  have nv : towerValuation z i.value ≠ 0 := (map_ne_zero _).mpr (ei ▸ (map_ne_zero _).mpr nz)
  have finite : AnalyticPoles.order i.f z ≠ ⊤ := by
    intro top
    exact nv (va.trans (by rw [top]; rfl))
  have atz : meromorphicRootMobius g.val (z:ℂ) = (z:ℂ) := by
    simpa only [meromorphicRootMobius,ofComplex_apply] using congrArg UpperHalfPlane.coe fixz
  have sign := involution_order_sign (meromorphicRootMobius_analytic g.val z) atz der (i.modular.2.1 z) finite
    (c := 1) (by simpa only [one_mul] using invariant_germ i g.val fixed z)
  have parity : Even (AnalyticPoles.order i.f z).untop₀ := by
    rw [neg_one_zpow_eq_ite] at sign
    split at sign
    · assumption
    · norm_num at sign
  rw [← ei,va,← WithTop.coe_untop₀_of_ne_top finite,DiscCenter.expNegOrder_coe,log_exp,neg_neg]
  exact even_iff_two_dvd.mp parity

end OggCES.J0.DyadicCharacter

