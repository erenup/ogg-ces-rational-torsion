import OggCES.GammaOneCuspidalGroups
import Definitions.Def_ModularCurve_QAdicPlace
import Definitions.Def_AlgebraicCurve_PlaceEvaluationAlgebra
import Theorems.Thm_ModularCurve_order_jqModC
import Theorems.Thm_ModularCurve_order_coeffMap

/-! # The rational cusp at infinity on the Fourier model of X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve
variable (N : ℕ)

theorem geometricJ_order : (qSeriesBar (AlgebraicClosure ℚ) (x1FunctionFieldBar N) (geometricJ N)).order = -1 :=
  order_jqModC _

theorem geometricJ_ne_zero : geometricJ N ≠ 0 :=
  ne_zero_of_order_eq_neg_one (geometricJ_order N)

/-- The valuation ring of Fourier expansions regular in the width-one parameter. -/
def infinityPlace : GeometricPlace N :=
  qInftyPlaceBar _ _ ⟨geometricJ N,geometricJ_order N⟩

theorem infinity_pole : (infinityPlace N).ord (geometricJ N) < 0 := by
  by_contra! h
  exact (isCusp_qInftyPlaceBar _ ⟨geometricJ N,geometricJ_order N⟩ (geometricJ_order N))
    ((infinityPlace N).mem_toValuationSubring_of_ord_nonneg_alt (geometricJ_ne_zero N) h)

theorem infinity_fixed (σ : GaloisGroup) :
    arithmeticGalois (x1FunctionField N) σ • infinityPlace N = infinityPlace N := by
  apply Place.ext
  rw [SemilinearAut.smul_toValuationSubring]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  change 0 ≤ ((arithmeticGalois (x1FunctionField N) σ⁻¹ • x : x1FunctionFieldBar N) :
    LaurentSeries (AlgebraicClosure ℚ)).order ↔ 0 ≤ (x : LaurentSeries (AlgebraicClosure ℚ)).order
  rw [coe_arithmeticGalois_smul,order_coeffMap (RingHom.injective _)]

def infinityCusp : RationalCusp N := ⟨infinityPlace N,infinity_pole N,infinity_fixed N⟩

end OggCES.J1.Cuspidal

