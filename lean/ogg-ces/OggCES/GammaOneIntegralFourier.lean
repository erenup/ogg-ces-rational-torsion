import Definitions.Def_ModularCurve_X1
import OggCES.AllLevelTwistedSquareCriterion

/-! # Integral Fourier fractions of the arithmetic field of X₁(N) -/

noncomputable section
namespace OggCES.J1.Fourier
open OggCES.J0 ModularCurve CongruenceSubgroup CongruenceFourier IntegralFourier
open scoped MatrixGroups

theorem asLaurent_integral_series (a : PowerSeries ℤ) :
    JFourier.asLaurent ℚ (algebraMap _ K a) = intSeriesC ℚ a := by
  simp only [JFourier.asLaurent, RingHom.comp_apply, specialize_series,
    IsFractionRing.lift_algebraMap, intSeriesC]

/-- Every element of the arithmetic field defined by ratios of forms with integral
q-expansions is a fraction of integral series in the original width-one coordinate. -/
theorem qExp_field_integral_fractions (Γ : Subgroup SL(2,ℤ)) :
    (qExpFunctionFieldC ℚ Γ).toSubfield ≤ (JFourier.asLaurent ℚ).fieldRange := by
  let F : IntermediateField ℚ (LaurentSeries ℚ) :=
    { (JFourier.asLaurent ℚ).fieldRange with
      algebraMap_mem' := fun q ↦ ⟨algebraMap ℚ K q, RingHom.map_rat_algebraMap _ q⟩ }
  have inc : qExpFunctionFieldC ℚ Γ ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro v ⟨k, f, g, a, b, _, _, _, rfl⟩
    refine ⟨algebraMap _ K a / algebraMap _ K b, ?_⟩
    rw [map_div₀, asLaurent_integral_series, asLaurent_integral_series]
  exact inc

/-- The canonical Fourier fraction of a function on the actual X₁(N) field. -/
def fraction (N : ℕ) : x1FunctionField N →+* K :=
  (JFourier.asLaurent ℚ).rangeRestrictFieldEquiv.symm.toRingHom.comp
    (Subfield.inclusion (qExp_field_integral_fractions (Gamma1 N)))

theorem fraction_spec (N : ℕ) (x : x1FunctionField N) :
    JFourier.asLaurent ℚ (fraction N x) = x.val :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _

set_option maxHeartbeats 1400000 in
theorem fraction_of_level_dvd {M N : ℕ} (dvd : M ∣ N) (x : x1FunctionField M) :
    fraction N (IntermediateField.inclusion (x1FunctionFieldC_le_of_dvd ℚ dvd) x) = fraction M x := by
  exact (JFourier.asLaurent ℚ).injective
    ((fraction_spec N (IntermediateField.inclusion (x1FunctionFieldC_le_of_dvd ℚ dvd) x)).trans
      ((IntermediateField.coe_inclusion (x1FunctionFieldC_le_of_dvd ℚ dvd) x).trans
        (fraction_spec M x).symm))

/-- The Euler exponent pattern of a nonzero rational level Γ₁(N) function. -/
def pattern (N p : ℕ) [Fact p.Prime] : Additive (x1FunctionField N)ˣ →+ (ℕ → ZMod p) :=
  (Weierstrass.pattern p).comp ((padic p).comp (Units.map (fraction N).toMonoidHom).toAdditive)

theorem hahn_fraction (N : ℕ) (x : x1FunctionField N) :
    OggCES.CDT.WeakFields.integerFractionAt one_pos (fraction N x) =
      laurentAt one_pos (FourierBaseChange.coefficients ℂ x.val) := by
  rw [← fraction_spec N x, FourierBaseChange.coefficients_asLaurent]
  exact (laurentAt_classical one_pos _).symm

/-- A congruence tower square with the Fourier expansion of an actual Γ₁(N)
rational function has vanishing binary pattern, at the original width. -/
theorem pattern_zero_of_tower_square (N : ℕ) (f : (x1FunctionField N)ˣ) (y : tower)
    (square : y.val^2 = laurentAt one_pos (FourierBaseChange.coefficients ℂ f.val.val)) :
    pattern N 2 (Additive.ofMul f) = 0 :=
  DyadicCharacter.fraction_pattern_zero_of_tower_square one_pos (Units.map (fraction N).toMonoidHom f)
    y (square.trans (hahn_fraction N f.val).symm)

end OggCES.J1.Fourier

