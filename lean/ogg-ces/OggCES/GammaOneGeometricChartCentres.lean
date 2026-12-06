import OggCES.GammaOneGeometricIntegralFibre
import Theorems.Thm_AlgebraicCurve_CurveModel_ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_pointEquivPlace_of_comp_eq_specMap_comp
import Theorems.Thm_AlgebraicCurve_TwoChartIntegralModel_ringEquiv_functionField_apply_eq_algebraMap_germ_iotaInf_of_iotaFin

/-! # The two affine centres of a geometric Fourier place on X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open CongruenceSubgroup TopologicalSpace OggCES.GenericFibre OggCES.J1.Cuspidal

set_option quotPrecheck false
variable {N r : ℕ} [NeZero N]
local notation "Fone" => ↥(x1FunctionField N)
local notation "Fbar" => ↥(x1FunctionFieldBar N)
local notation "Xint" => integralCurve N r
local notation "jone" => rationalCoordinate N
local notation "Rloc" => ↥(GaloisRep.ratLocalizedAt r)
local notation "Cbar" => AlgebraicClosure ℚ
local instance : Fact (jone ≠ 0) := ⟨rational_coordinate_ne_zero N⟩
local instance : IsIntegral Xint := integralCurve_integral N r
local notation "Bfin" => ↥(TwoChartIntegralModel.chartAlgFin Rloc Fone jone)
local notation "Binf" => ↥(TwoChartIntegralModel.chartAlgInf Rloc Fone jone)
local notation "ιfin" => TwoChartIntegralModel.ιFin Rloc Fone jone
local notation "ιinf" => TwoChartIntegralModel.ιInf Rloc Fone jone
local notation "ιq" => rationalFunctionHom (x1FunctionField N)

/-- A geometric point lying in the chart evaluates every integral chart
function to its residue in the valuation ring of its Fourier place. -/
def HasFourierChartCentre (M : CurveModel Cbar Fbar) (m : M.C ⟶ Xint)
    {B : Type} [CommRing B] (ι : Spec (CommRingCat.of B) ⟶ Xint) (a : B →+* Fone) : Prop :=
  ∀ (x : {q : Spec (CommRingCat.of Cbar) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (β : B →+* Cbar), x.1 ≫ m = Spec.map (CommRingCat.ofHom β) ≫ ι →
    ∀ b : B, ιq (a b) - algebraMap Cbar Fbar (β b) ∈ (M.pointEquivPlace x).toValuationSubring.nonunits

set_option backward.isDefEq.respectTransparency.types false in
private theorem centre_of_germ (M : CurveModel Cbar Fbar) (m : M.C ⟶ Xint)
    (η : m (genericPoint M.C) = genericPoint Xint) (φ : Fone ≃+* (Xint).functionField)
    (field : ∀ x : Fone, (rationalPullback m η).hom (φ x) = M.ffEquiv (ιq x))
    {B : Type} [CommRing B] (ι : Spec (CommRingCat.of B) ⟶ Xint) [IsOpenImmersion ι]
    [Nonempty (Scheme.Opens.toScheme (ι ''ᵁ ⊤))] (a : B →+* Fone)
    (pin : ∀ b : B, φ (a b) = ((Xint).germToFunctionField (ι ''ᵁ ⊤)).hom
      ((ι.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b))) :
    HasFourierChartCentre M m ι a := by
  let U := ι ''ᵁ ⊤
  have mem : genericPoint Xint ∈ U :=
    ((genericPoint_spec Xint).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  let : Nonempty (Scheme.Opens.toScheme (m ⁻¹ᵁ U)) := ⟨⟨genericPoint M.C,show m (genericPoint M.C) ∈ U from η ▸ mem⟩⟩
  intro x β eqn b
  have e := ConcreteCategory.congr_hom (germ_rationalPullback m η U mem)
    ((ι.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b))
  have compat : M.ffEquiv (ιq (a b)) = (M.C.germToFunctionField (m ⁻¹ᵁ U)).hom
      ((m.app U).hom ((ι.appIso ⊤).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b))) := by
    rw [← field,pin]
    exact e
  have v := M.ffEquiv_symm_germToFunctionField_sub_algebraMap_mem_nonunits_pointEquivPlace_of_comp_eq_specMap_comp
    m ι x β eqn b
  change M.ffEquiv.symm (_ : M.C.functionField) - _ ∈ _ at v
  rwa [← compat,RingEquiv.symm_apply_apply] at v

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2200000 in
/-- The same geometric model and the same field comparison identify the
centres on the finite and reciprocal j-charts. -/
theorem fourier_chart_centres (M : CurveModel Cbar Fbar) (m : M.C ⟶ Xint)
    (η : m (genericPoint M.C) = genericPoint Xint) (φ : Fone ≃+* (Xint).functionField)
    (fin : ∀ b : Bfin, φ (b:Fone) = ((Xint).germToFunctionField (finiteOpen N r)).hom (finiteSection N r b))
    (field : ∀ x : Fone, (rationalPullback m η).hom (φ x) = M.ffEquiv (ιq x)) :
    HasFourierChartCentre M m ιfin (algebraMap Bfin Fone) ∧ HasFourierChartCentre M m ιinf (algebraMap Binf Fone) := by
  refine ⟨centre_of_germ M m η φ field ιfin _ fin,?_⟩
  let yi : TwoChartIntegralModel.XInf Rloc Fone jone := (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum Binf)
  let U := ιinf ''ᵁ ⊤
  let : Nonempty (Scheme.Opens.toScheme U) := ⟨⟨(ιinf).base yi,yi,trivial,rfl⟩⟩
  apply centre_of_germ M m η φ field ιinf
  intro b
  have atFin (y : TwoChartIntegralModel.XFin Rloc Fone jone) (v : Bfin) :
      φ (v:Fone) = algebraMap ((Xint).presheaf.stalk ((ιfin).base y)) (Xint).functionField
        (((Xint).presheaf.germ (finiteOpen N r) ((ιfin).base y) ⟨y,trivial,rfl⟩).hom (finiteSection N r v)) := by
    rw [fin]
    change _ = (((Xint).presheaf.germ (finiteOpen N r) ((ιfin).base y) _ ≫
      (Xint).presheaf.stalkSpecializes _).hom (finiteSection N r v))
    rw [TopCat.Presheaf.germ_stalkSpecializes]
  have atInf := TwoChartIntegralModel.ringEquiv_functionField_apply_eq_algebraMap_germ_iotaInf_of_iotaFin
    Rloc Fone jone φ atFin yi b
  refine atInf.trans ?_
  change (((Xint).presheaf.germ U ((ιinf).base yi) _ ≫ (Xint).presheaf.stalkSpecializes _).hom _) = _
  rw [TopCat.Presheaf.germ_stalkSpecializes]

end OggCES.J1.GoodReduction

