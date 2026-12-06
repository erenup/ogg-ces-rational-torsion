import OggCES.CuspidalFourierCoordinates
import OggCES.GammaZeroAtkinLehnerFactors
import OggCES.CubicCuspNormalization
import RationalFourierTorsion
import Theorems.Thm_ModularCurve_exists_isFrickeAutFull_of_neZero

/-! # The width-N expansion and the geometric zero cusp of X₀(N) -/

noncomputable section
namespace OggCES.J0.RationalFourier
open AlgebraicCurve ModularCurve IntegralFourier CongruenceFourier CubicCharacter CubicDescent
open UpperHalfPlane ModularGroup

variable (N : ℕ) [NeZero N]
local notation "E" => fieldEquiv N
local notation "W" => frickeInvolutionFull N
local notation "C" => AlgebraicClosure ℚ

private def frickePreimage : jField N ≃+* jField N :=
  ((fieldEquiv N).trans (frickeInvolutionFull N).symm.toRingEquiv).trans (fieldEquiv N).symm

private def fourierCoordinate {d : ℕ} (dp : 0 < d) (dn : d ∣ N) : jField N :=
  ⟨substitute d dp.ne' j, jField_generator dp.ne' dn⟩

private theorem actual_coordinate {d : ℕ} (dp : 0 < d) (dn : d ∣ N) :
    E (fourierCoordinate N dp dn) = AtkinLehnerSigns.coordinate N dn := by
  let : NeZero d := ⟨dp.ne'⟩
  apply Subtype.ext
  exact (laurent_substitute d j).trans (congrArg (qExpand ℚ d) laurent_j)

private theorem fricke_coordinate {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (ab : a*b = N) :
    frickePreimage N (fourierCoordinate N ap (Dvd.intro b ab)) =
      fourierCoordinate N bp (Dvd.intro_left a ab) := by
  let : NeZero a := ⟨ap.ne'⟩
  let : NeZero b := ⟨bp.ne'⟩
  apply (fieldEquiv N).injective
  change E ((fieldEquiv N).symm ((frickeInvolutionFull N).symm (E _))) = E _
  rw [RingEquiv.apply_symm_apply]
  apply (frickeInvolutionFull N).injective
  rw [AlgEquiv.apply_symm_apply, actual_coordinate, actual_coordinate]
  exact ((isFrickeAutFull_frickeInvolutionFull N (exists_isFrickeAutFull_of_neZero N))
    b a ((Nat.mul_comm b a).trans ab) inferInstance inferInstance).symm

private theorem inversion_dilation {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (ab : a*b = N) (z : ℍ) :
    dilatePoint a ap (S • dilatePoint N (NeZero.pos N) z) = S • dilatePoint b bp z := by
  apply UpperHalfPlane.ext
  change (a : ℂ)*(↑(S • dilatePoint N (NeZero.pos N) z) : ℂ) = _
  simp only [UpperHalfPlane.modular_S_smul, dilatePoint]
  rw [← ab]
  push_cast
  have na : (a : ℂ) ≠ 0 := by exact_mod_cast ap.ne'
  have nb : (b : ℂ) ≠ 0 := by exact_mod_cast bp.ne'
  field_simp [na, nb, z.ne_zero]

private theorem transform_coordinate {a b : ℕ} (ap : 0 < a) (bp : 0 < b) (ab : a*b=N) :
    towerMultiply (NeZero.pos N) (modularSlash S (dilatedJGenerator a ap).value) =
      (dilatedJGenerator b bp).value := by
  rw [modularSlash_value, towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  rw [TowerGenerator.multiply_function, Function.comp_apply, TowerGenerator.slash_f, ModularForm.SL_slash_apply]
  simp only [neg_zero, zpow_zero, mul_one]
  change analyticJ (dilatePoint a ap (S • dilatePoint N (NeZero.pos N) z)) = analyticJ (dilatePoint b bp z)
  rw [inversion_dilation N ap bp ab, analyticJ_invariant]

/-- The actual inverse Fricke operation is Fourier expansion after z ↦ −1/(Nz),
on every element of the rational function field, including composite levels. -/
theorem fricke_preimage_expansion (f : jField N) :
    fieldEmbedding N ((fieldEquiv N).symm ((frickeInvolutionFull N).symm (E f))) =
      towerMultiply (NeZero.pos N) (modularSlash S (fieldEmbedding N f)) := by
  let L := (fieldEmbedding N).comp (frickePreimage N).toRingHom
  let R := ((towerMultiply (NeZero.pos N)).comp (modularSlash S).toRingHom).comp (fieldEmbedding N)
  let V := (L.eqLocusField R).map (jField N).subtype
  have span : jField N ≤ V := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨a, nz, ⟨b, ab⟩, rfl⟩
    have ap := Nat.pos_of_ne_zero nz
    have bp := Nat.pos_of_mul_pos_left (ab ▸ NeZero.pos N)
    let u := fourierCoordinate N ap (Dvd.intro b ab.symm)
    refine ⟨u, ?_, rfl⟩
    change fieldEmbedding N (frickePreimage N (fourierCoordinate N ap _)) =
      towerMultiply (NeZero.pos N) (modularSlash S (dilatedJGenerator a ap).value)
    rw [fricke_coordinate N ap bp ab.symm]
    exact (transform_coordinate N ap bp ab.symm).symm
  obtain ⟨g, hg, eqn⟩ := span f.property
  exact (Subtype.ext eqn : g = f) ▸ hg

theorem cuspInfty_tower_order (f : jField N) (nf : f ≠ 0) :
    (fieldEmbedding N f).val.order = ((cuspInftyBar N).ord (geometric N f) : ℚ) := by
  let u : Functions N := Additive.ofMul (Units.mk0 f nf)
  exact (embedding_order u).trans (congrArg (Int.cast : ℤ → ℚ)
    (UpstreamModular.cuspInfty_order_fourier N u).symm)

/-- The normalized valuation of a rational function at the geometric zero
cusp is N times its Puiseux order after the slash by S. -/
theorem cuspZero_order_fourier (f : jField N) (nf : f ≠ 0) :
    (N : ℚ)*(modularSlash S (fieldEmbedding N f)).val.order =
      ((cuspZeroBar N).ord (geometric N f) : ℚ) := by
  let g := (fieldEquiv N).symm ((frickeInvolutionFull N).symm (E f))
  have ng : g ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr ((map_ne_zero E).mpr nf))
  have back : W (E g) = E f := by simp only [g, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have image : frickeInvolutionBar N (geometric N g) = geometric N f :=
    (geomAut_coeffEmb C (modularFunctionFieldFull N) W (E g)).trans
      (congrArg (rationalFunctionHom (modularFunctionFieldFull N)) back)
  have ord := Place.ord_smul (frickeInvolutionBar N) (cuspInftyBar N) (geometric N g)
  rw [image] at ord
  have div := divide_order (NeZero.pos N) (fieldEmbedding N g) ((map_ne_zero _).mpr ng)
  rw [show towerDivide (NeZero.pos N) (fieldEmbedding N g) = modularSlash S (fieldEmbedding N f) from
    (congrArg (towerDivide (NeZero.pos N)) (fricke_preimage_expansion N f)).trans (towerDivide_multiply _ _),
    cuspInfty_tower_order N g ng, ← ord] at div
  exact (mul_comm ..).trans ((eq_div_iff (by exact_mod_cast NeZero.ne N : (N : ℚ) ≠ 0)).mp div)

end OggCES.J0.RationalFourier

