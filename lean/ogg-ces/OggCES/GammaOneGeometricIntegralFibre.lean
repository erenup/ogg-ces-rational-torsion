import OggCES.GammaOneIntegralModelField
import OggCES.GeometricGenericFibreMap
import Theorems.Thm_ModularCurve_exists_curveModel_iso_genericFibre_galoisCompat_chartPin_twoChartIntegralModel
import Theorems.Thm_ModularCurve_exists_eq_algebraMap_of_isAlgebraic_qExpFunctionFieldC
import Theorems.Thm_ModularCurve_transcendental_jqModC

/-! # Fourier pullback from the integral model to its actual geometric generic fibre -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open CongruenceSubgroup TopologicalSpace OggCES.GenericFibre OggCES.J1.Cuspidal

variable (N r : ℕ) [NeZero N] [Fact r.Prime]
local notation "Fone" => x1FunctionField N
local notation "Fbar" => x1FunctionFieldBar N
local notation "Xint" => integralCurve N r
local notation "mcurve" => integralCurveMap N r
local notation "Jrat" => rationalCoordinate N
local notation "Rloc" => GaloisRep.ratLocalizedAt r
local notation "Cbar" => AlgebraicClosure ℚ
local notation "tgen" => JZeroNeronObjectAtP.genPt r
local instance : Fact (Jrat ≠ 0) := ⟨rational_coordinate_ne_zero N⟩
local instance : IsIntegral Xint := integralCurve_integral N r

omit [NeZero N] in
private theorem coordinate_transcendental (A : Algebra ℚ Fone) :
    letI : Algebra ℚ Fone := A
    Transcendental ℚ Jrat := by
  have eqn : A = (x1FunctionField N).toSubalgebra.algebra := Subsingleton.elim _ _
  subst A
  let : Algebra ℚ Fone := (x1FunctionField N).toSubalgebra.algebra
  intro h
  have a := h.algHom (Fourier.fraction N).toRatAlgHom
  change IsAlgebraic ℚ (Fourier.fraction N Jrat) at a
  rw [fraction_rationalCoordinate] at a
  exact OggCES.J0.IntegralFourier.j_transcendental a

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
/-- On the geometric generic fibre the scheme pullback of each rational
function is its Fourier coefficient embedding. The same fibre identifies
the Galois action on points with the arithmetic action on places. -/
theorem exists_geometric_integral_fibre :
    ∃ (M : CurveModel Cbar Fbar) (e : M.C ⟶ pullback mcurve tgen) (_ : IsIso e),
      e ≫ pullback.snd mcurve tgen = M.toBase ∧
      (∀ (σ : Cbar ≃ₐ[ℚ] Cbar) (x x' : {q : Spec (CommRingCat.of Cbar) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
        x'.1 ≫ e ≫ pullback.fst mcurve tgen = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.1 ≫ e ≫ pullback.fst mcurve tgen →
          M.pointEquivPlace x' = arithmeticGalois Fone σ • M.pointEquivPlace x) ∧
      let m := e ≫ pullback.fst mcurve tgen
      ∃ (hη : m (genericPoint M.C) = genericPoint Xint) (φ : Fone ≃+* (Xint).functionField),
        (∀ a : Rloc, φ (algebraMap Rloc Fone a) = SemistableModel.baseToFunctionField mcurve a) ∧
        (∀ b : TwoChartIntegralModel.chartAlgFin Rloc Fone Jrat,
          φ (b : Fone) = ((Xint).germToFunctionField (finiteOpen N r)).hom (finiteSection N r b)) ∧
        ∀ x : Fone, (rationalPullback m hη).hom (φ x) = M.ffEquiv (rationalFunctionHom Fone x) := by
  let K := Fone
  obtain ⟨M,e,iso,baseCurve,galois,chart,pin⟩ := exists_curveModel_iso_genericFibre_galoisCompat_chartPin_twoChartIntegralModel
    Fone r Jrat (coordinate_transcendental N _) (finite_over_coordinate N _)
    (exists_eq_algebraMap_of_isAlgebraic_qExpFunctionFieldC (Gamma1 N))
  refine ⟨M,e,iso,baseCurve,galois,?_⟩
  let m := e ≫ pullback.fst mcurve tgen
  have : Flat tgen := JZeroNeronObjectAtP.flat_geometric_generic_point r
  have : Flat m := by dsimp only [m]; infer_instance
  let η := genericPoint_image m
  let q := rationalPullback m η
  obtain ⟨φ,fin,base⟩ := exists_integral_model_field N r
  refine ⟨η,φ,base,fin,?_⟩
  have := finite_chart_fraction_ring N r
  have eqn : q.hom.comp φ.toRingHom = M.ffEquiv.toRingHom.comp (rationalFunctionHom Fone) := by
    apply IsFractionRing.ringHom_ext (A := ↥(TwoChartIntegralModel.chartAlgFin Rloc K Jrat))
    intro b
    change q.hom (φ (b : K)) = M.ffEquiv (rationalFunctionHom Fone (b : K))
    rw [fin]
    let U := finiteOpen N r
    have mem : genericPoint Xint ∈ U :=
      ((genericPoint_spec Xint).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
    calc
      _ = (M.C.germToFunctionField (m ⁻¹ᵁ U)).hom ((m.app U).hom (finiteSection N r b)) :=
        ConcreteCategory.congr_hom (germ_rationalPullback m η U mem) _
      _ = _ := by
        apply M.ffEquiv.symm.injective
        rw [RingEquiv.symm_apply_apply]
        exact Subtype.ext (pin b)
  exact fun x ↦ RingHom.congr_fun eqn x

end OggCES.J1.GoodReduction
