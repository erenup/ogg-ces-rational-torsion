import OggCES.DyadicEllipticInterior
import OggCES.DyadicJShiftFourier
import OggCES.GenusZeroUnitFactorization
import OggCES.CubicNormThreeSplit

/-! # Interior orders and rational factorizations of j−1728 -/

noncomputable section
set_option maxHeartbeats 1600000
namespace OggCES.J0.DyadicCharacter
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  CubicCharacter IntegralFourier FourierDivisor LargePrime CubicDescent
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- The only interior zeros of j−1728 have analytic order exactly two. -/
theorem interior_order_jMinus1728 {N : ℕ} (np : 0 < N) (z : ℍ) :
    -log (towerValuation z (fieldEmbedding N (jMinus1728 N).toMul.val)) =
      if analyticJ z = 1728 then 2 else 0 := by
  have coord : functionHom np.ne' (rationalJ N) = polynomialBase ℚ N np.ne' X := by
    apply Subtype.ext
    exact (polynomialBase_X ℚ N np.ne').symm
  have c : polynomialBase ℚ N np.ne' (C (1728:ℚ)) = (1728:field ℚ N np.ne') := by
    rw [polynomialBase_C,map_ofNat]
  change -log (towerValuation z (rationalFixedEmbedding N (rationalJ N - 1728)).val) = _
  rw [towerValuation_rational np,map_sub,map_ofNat,coord,← c,← map_sub]
  have ord := interior_polynomial_order np (X-C (1728:ℚ)) (X_sub_C_ne_zero _) separable_X_sub_C z
  by_cases ell : analyticJ z = 1728
  · simpa [ell,jIndex] using ord
  · simpa [ell,sub_eq_zero] using ord

theorem even_interior_jMinus1728 {N : ℕ} (np : 0 < N) : InteriorMultiple 2 (jMinus1728 N) := by
  intro z
  rw [interior_order_jMinus1728 np z]
  split <;> simp

private theorem splits_forgetful {M N n : ℕ} (mp : 0 < M) (np : 0 < N) (dm : M ∣ N)
    (f : Functions M) (split : Splits (openDivisor mp.ne') n f) :
    Splits (openDivisor np.ne') n (Forgetful.pullFunctions dm f) := by
  obtain ⟨u,h,du,eqn⟩ := split
  let P := Forgetful.pullFunctions dm
  refine ⟨P u,P h,?_,?_⟩
  · exact (Forgetful.pull_principal mp.ne' np.ne' dm u).trans (by rw [du,map_zero])
  · exact (congrArg P eqn).trans ((map_add P u (n • h)).trans (congrArg (P u + ·) (map_nsmul P n h)))

private theorem forgetful_jMinus1728 {M N : ℕ} (dm : M ∣ N) :
    Forgetful.pullFunctions dm (jMinus1728 M) = jMinus1728 N := by
  let i := Subfield.inclusion (jField_mono dm)
  have base : i (rationalJ M) = rationalJ N := Subtype.ext rfl
  apply Additive.toMul.injective
  apply Units.ext
  change i (rationalJ M - 1728) = rationalJ N - 1728
  rw [map_sub,map_ofNat,base]

/-- Factorization of j−1728 pulls up along the forgetful map X₀(N) → X₀(M). -/
theorem pull_jMinus1728_split {M N : ℕ} (np : 0 < N) (dm : M ∣ N) (mp : 0 < M)
    (split : Splits (openDivisor mp.ne') 2 (jMinus1728 M)) :
    Splits (openDivisor np.ne') 2 (jMinus1728 N) :=
  forgetful_jMinus1728 dm ▸ splits_forgetful mp np dm _ split

/-- At every multiple of 3, 4, or 7 the rational function j−1728 is a
rational modular unit times the square of a rational function on X₀(N). -/
theorem jMinus1728_split_of_small_divisor {N : ℕ} (np : 0 < N) (level : 3 ∣ N ∨ 4 ∣ N ∨ 7 ∣ N) :
    Splits (openDivisor np.ne') 2 (jMinus1728 N) := by
  have split {M : ℕ} [NeZero M] (dm : M ∣ N) (genus : M ∈ ModularCurve.genusZeroLevels)
      (no : ¬ ∃ d : ZMod M, d^2 = -1) : Splits (openDivisor np.ne') 2 (jMinus1728 N) := by
    let mp := NeZero.pos M
    obtain ⟨y,hy⟩ := (open_iff_even_interior mp no _).mpr (even_interior_jMinus1728 mp)
    exact pull_jMinus1728_split np dm mp (UpstreamModular.unit_factorization_genus_zero genus 2 _ y hy)
  rcases level with three | four | seven
  · exact split three (by decide) (by decide)
  · exact split four (by decide) (by decide)
  · exact split seven (by decide) (by decide)

end OggCES.J0.DyadicCharacter
