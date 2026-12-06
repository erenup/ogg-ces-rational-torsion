import OggCES.GammaOnePrescribedPower
import OggCES.GammaOneDyadicSectionCharts
import OggCES.GammaOneGeometricIntegralFibre
import OggCES.FrameOrderComparison

/-! # Replacing a section radicand by the prescribed rational Hecke function -/

noncomputable section
namespace OggCES.J1.GoodReduction.DyadicModel

open CategoryTheory AlgebraicGeometry AlgebraicCurve ModularCurve TopologicalSpace
open OggCES.GenericFibre OggCES.DyadicPicard OggCES.DyadicCover OggCES.J1.Cuspidal
open scoped MonoidalCategory
variable (N : ℕ) [NeZero N]
local notation "Cbar" => AlgebraicClosure ℚ
local notation "Fone" => x1FunctionField N
local notation "Fbar" => x1FunctionFieldBar N
local notation "Xint" => integralCurve N 2
local notation "I" => rationalFunctionHom Fone
local notation "Rloc" => GaloisRep.ratLocalizedAt 2
local instance : IsIntegral Xint := integralCurve_integral N 2

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
/-- A square-trivial integral line specializing to the trivial line and
having the prescribed geometric divisor class gives square charts for a
single rational scalar twist of the prescribed rational function. -/
theorem square_charts_of_frame_class (good : ¬ 2 ∣ N)
    (M : CurveModel Cbar Fbar) (m : M.C ⟶ Xint) (η : m (genericPoint M.C) = genericPoint Xint)
    (φ : Fone ≃+* (Xint).functionField)
    (base : ∀ a : Rloc, φ (algebraMap Rloc Fone a) = SemistableModel.baseToFunctionField (integralCurveMap N 2) a)
    (field : ∀ x : Fone, (rationalPullback m η).hom (φ x) = M.ffEquiv (I x))
    (L : (Xint).Modules) (line : Scheme.Modules.IsInvertible L) (pairing : Nonempty (L ⊗ L ≅ 𝟙_ _))
    (special : Nonempty ((Scheme.Modules.pullback (primeProjection N)).obj L ≅ 𝟙_ _))
    (D : GeometricDegreeZero N) (C : M.FrameCoordinates ((Scheme.Modules.pullback m).obj L))
    (same : (QuotientAddGroup.mk C.divisor : Pic Cbar Fbar) = QuotientAddGroup.mk D.val)
    (κ : Foneˣ) (ordκ : ∀ w : GeometricPlace N, w.ord (I κ.val) = 2*D.val w) :
    ∃ b : ℚˣ, HasLocalSquareCharts (φ (algebraMap ℚ Fone b.val * κ.val)) := by
  obtain ⟨d,c,charts⟩ := section_radicand_square_charts N good L line pairing special
  let k := Units.map φ.symm.toMonoidHom d.radicand
  have hk : φ k.val = d.radicand.val := φ.apply_symm_apply _
  obtain ⟨a,orders⟩ := d.orders_from_line_coordinates M m η C
  have ord (w : GeometricPlace N) : w.ord (I k.val) = 2*(C.divisor w + w.ord a.val) := by
    have e := orders w
    change w.ord (M.ffEquiv.symm ((rationalPullback m η).hom d.radicand.val)) = _ at e
    rwa [← hk,field,RingEquiv.symm_apply_apply] at e
  obtain ⟨E,_,_,half⟩ := divide_compact_divisor N 2 (by decide) k (fun w ↦ ⟨_,ord w⟩)
  have cls := half_class_from_frame_orders N D E C.divisor same a (fun w ↦ by
    have e := half w
    have o := ord w
    change (2:ℤ)*E.val w = _ at e
    omega)
  obtain ⟨b,h,eqn⟩ := proportional_power_of_same_divided_class N (n:=2) (by decide)
    k κ E D cls (fun w ↦ (half w).symm) ordκ
  let c' := Units.map (algebraMap Rloc ℚ).toMonoidHom c⁻¹
  refine ⟨c'*b,charts.of_square_factor (Units.map φ.toMonoidHom h) ?_⟩
  have scalar : algebraMap ℚ Fone c'.val = algebraMap Rloc Fone (c⁻¹).val :=
    (IsScalarTower.algebraMap_apply Rloc ℚ Fone _).symm
  change _ = (φ h.val)^2 * φ (algebraMap ℚ Fone (c'*b).val * κ.val)
  rw [← base,← hk,← map_mul,← map_pow,← map_mul]
  apply congrArg φ
  have values := congrArg Units.val eqn
  change k.val = algebraMap ℚ Fone b.val * (κ.val*h.val^2) at values
  rw [values,Units.val_mul,map_mul,scalar]
  ring

end OggCES.J1.GoodReduction.DyadicModel

