import OggCES.GammaZeroAtkinLehnerRational
import OggCES.GammaZeroSquarefreeCuspidalClasses
import Theorems.Thm_ModularCurve_ord_heckeAlphaC_jGeomGen_neg_iff_ord_heckeBetaC_jGeomGen_neg
import Theorems.Thm_ModularCurve_coeffEmb_jqN
import Definitions.Def_AlgebraicCurve_PlaceEvaluationAlgebra

/-! # Partial Atkin–Lehner action on cusp places and their rational divisor classes -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular
open P2MW.S_ModularCurve_ord_heckeAlphaC_jGeomGen_neg_iff_ord_heckeBetaC_jGeomGen_neg.CuspsLegsE4

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "E" => modularFunctionFieldBar N
local notation "j" => CharPModel.jBar N

def geometricCoordinate {d : ℕ} (dn : d ∣ N) : E :=
  ⟨coeffEmb C (coordinate N dn).val, coeffEmb_mem_laurentBaseChange C (coordinate N dn).property⟩

theorem geometricCoordinate_congr {d e : ℕ} (dn : d ∣ N) (en : e ∣ N) (eqn : d = e) :
    geometricCoordinate N dn = geometricCoordinate N en := by subst e; rfl

theorem geometricCoordinate_one : geometricCoordinate N (one_dvd N) = j := by
  apply Subtype.ext
  change coeffEmb C (qExpand ℚ 1 jq) = coeffEmb C jq
  rw [qExpand_one_apply]

theorem geometricCoordinate_series {d : ℕ} [NeZero d] (dn : d ∣ N) :
    (geometricCoordinate N dn).val = jqNModC C d := coeffEmb_jqN C d

theorem pointAction_coordinate (p : exactPrimes N) {d : ℕ} (dn : d ∣ N) :
    pointAction N p • geometricCoordinate N dn =
      geometricCoordinate N (toggle_dvd (exactPrime_spec p).1 (exactPrime_spec p).2.1 dn) := by
  let embed (f : F₀) : E := ⟨coeffEmb C f.val, coeffEmb_mem_laurentBaseChange C f.property⟩
  exact (geomAut_coeffEmb C F₀ (fieldInvolution N p) (coordinate N dn)).trans
    (congrArg embed (field_coordinate N p dn))

private theorem j_image_series (p : exactPrimes N) [NeZero (p : ℕ)] :
    (pointAction N p • j : E).val = jqNModC C (p : ℕ) := by
  rw [← geometricCoordinate_one, pointAction_coordinate]
  have eqn : toggle (p : ℕ) 1 = p := by simp [toggle, (exactPrime_spec p).1.not_dvd_one]
  have image : geometricCoordinate N (toggle_dvd (exactPrime_spec p).1 (exactPrime_spec p).2.1 (one_dvd N)) =
      geometricCoordinate N (exactPrime_spec p).2.1 := by
    exact geometricCoordinate_congr N _ _ eqn
  rw [image, geometricCoordinate_series]

/-- The modular polynomial makes Wₚ(j) integral over the affine j-line. -/
theorem j_image_integral (p : exactPrimes N) :
    IsIntegral (Algebra.adjoin C ({j} : Set E)) (pointAction N p • j) := by
  let : Fact (p : ℕ).Prime := ⟨(exactPrime_spec p).1⟩
  obtain ⟨data, _⟩ := exists_modularPolynomialData_evalSymm (p : ℕ)
  apply isIntegral_adjoin_of_eval₂_eq_zero C _ data.Φ data.monic
  rw [Cuspidal.jBar_series, j_image_series]
  exact eval₂_aeval_jqModC_jqNModC_eq_zero C (p : ℕ) data

private theorem open_image (p : exactPrimes N) (v : Place C E) (reg : 0 ≤ v.ord j) :
    0 ≤ (pointAction N p • v).ord j := by
  have nz : j ≠ 0 := by
    intro zero
    apply jq_ne_zero
    exact (coeffEmb C).injective ((congrArg Subtype.val zero).trans (map_zero (coeffEmb C)).symm)
  have ord := SemilinearAut.ord_smul (pointAction N p) v (pointAction N p • j)
  rw [← mul_smul, pointAction_square, one_smul] at ord
  rw [ord]
  exact v.ord_nonneg_of_mem (v.mem_toValuationSubring_of_isIntegral_adjoin
    (v.mem_toValuationSubring_of_ord_nonneg_alt nz reg) (j_image_integral N p))

/-- A place lies over finite j precisely when its Wₚ-image does. -/
theorem pointAction_open_iff (p : exactPrimes N) (v : Place C E) :
    0 ≤ (pointAction N p • v).ord j ↔ 0 ≤ v.ord j := by
  refine ⟨fun h => ?_, open_image N p v⟩
  simpa only [← mul_smul, pointAction_square, one_smul] using open_image N p (pointAction N p • v) h

private theorem divisor_preserves_support (p : exactPrimes N) {D} (hd : D ∈ Cuspidal.geometricDivisors N) :
    SemilinearAut.degZeroSMulHom (pointAction N p) D ∈ Cuspidal.geometricDivisors N := by
  intro v reg
  change (pointAction N p • D.val) v = 0
  rw [SemilinearAut.divisor_smul_apply]
  apply hd
  apply (pointAction_open_iff N p _).mp
  simpa only [smul_inv_smul] using reg

/-- Galois invariance and cuspidal support are both preserved on divisors. -/
theorem divisor_preserves_rational (p : exactPrimes N) {D} (hd : D ∈ Cuspidal.rationalDivisors N) :
    SemilinearAut.degZeroSMulHom (pointAction N p) D ∈ Cuspidal.rationalDivisors N := by
  refine ⟨divisor_preserves_support N p hd.1, fun σ => ?_⟩
  change arithmeticGalois F₀ σ • pointAction N p • D.val = pointAction N p • D.val
  rw [← mul_smul, (arithmetic_commute N p σ).eq, mul_smul, hd.2 σ]

/-- The involution carries a rational cuspidal divisor representative to
another one, on the compact Jacobian at any level. -/
theorem rationalOperator_mem_cuspidal (p : exactPrimes N) (x : rationalJZero N)
    (hx : x ∈ rationalCuspidalPoints N) : rationalOperator N p x ∈ rationalCuspidalPoints N := by
  obtain ⟨D, ⟨support, fixed⟩, repr⟩ := (mem_rationalCuspidalPoints_iff_invariant_representative N x).mp hx
  change Pic0.mk D = x.val at repr
  apply (mem_rationalCuspidalPoints_iff_invariant_representative N _).mpr
  refine ⟨SemilinearAut.degZeroSMulHom (pointAction N p) D, divisor_preserves_rational N p ⟨support, fixed⟩, ?_⟩
  change Pic0.mk (SemilinearAut.degZeroSMulHom (pointAction N p) D) = pointAction N p • x.val
  rw [← SemilinearAut.pic0_smul_mk, repr]

end OggCES.J0.AtkinLehnerSigns

