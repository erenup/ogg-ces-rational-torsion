module

public import OggCES.CompactWeilDivisors
public import OggCES.LocalOrderComparison

/-! Restriction of intrinsic divisors to a Dedekind affine chart. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (i : Y ⟶ X) [IsOpenImmersion i]

/-- Restriction of a rational function from the generic stalk to that of an
open chart. -/
def openFunctionEquiv : X.functionField ≃+* Y.functionField :=
  (X.presheaf.stalkCongr (Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion i).symm) ≪≫
    asIso (i.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem openFunctionEquiv_stalk (p : Y) (s : X.presheaf.stalk (i p)) :
    openFunctionEquiv i (algebraMap (X.presheaf.stalk (i p)) X.functionField s) =
      algebraMap (Y.presheaf.stalk p) Y.functionField (i.stalkMap p s) := by
  have hc : X.presheaf.stalkSpecializes (genericPoint_specializes (i p)) ≫
      X.presheaf.stalkSpecializes ((Inseparable.of_eq (genericPoint_eq_of_isOpenImmersion i).symm).ge) ≫
      i.stalkMap (genericPoint Y) =
      i.stalkMap p ≫ Y.presheaf.stalkSpecializes (genericPoint_specializes p) := by
    rw [← Category.assoc,TopCat.Presheaf.stalkSpecializes_comp]
    exact i.stalkSpecializes_stalkMap _ _ (genericPoint_specializes p)
  exact congrArg (fun g : X.presheaf.stalk (i p) ⟶ Y.functionField ↦ g.hom s) hc

variable (R : CommRingCat.{0}) [IsDedekindDomain R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

def affineFunctionEquiv : X.functionField ≃+* K :=
  (openFunctionEquiv j).trans
    (IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K).toRingEquiv

set_option backward.isDefEq.respectTransparency false in
theorem order_on_affine (v : HeightOneSpectrum R)
    (x : X.functionField) :
    let p : Spec R := ⟨v.asIdeal,v.isPrime⟩
    letI : IsDiscreteValuationRing (X.presheaf.stalk (j p)) := by
      let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot (Localization.AtPrime v.asIdeal)
      let e₀ : Localization.AtPrime v.asIdeal ≃+* (Spec R).presheaf.stalk p := (StructureSheaf.stalkIso (R : Type) (p : PrimeSpectrum R)).toRingEquiv
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (e₀.trans (asIso (j.stalkMap p)).symm.commRingCatIsoToRingEquiv)
    Ring.ordFrac (X.presheaf.stalk (j p)) x = (v.valuation K (affineFunctionEquiv R j K x))⁻¹ := by
  let p : PrimeSpectrum R := ⟨v.asIdeal,v.isPrime⟩
  let S := (Spec R).presheaf.stalk p
  let : Algebra R S := (StructureSheaf.toStalk (R : Type) p).hom.toAlgebra
  let : IsLocalization.AtPrime S v.asIdeal := StructureSheaf.IsLocalization.to_stalk (R : Type) p
  let : IsDiscreteValuationRing S := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot S
  let : IsScalarTower R S (Spec R).functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    exact congrArg (fun h : R ⟶ (Spec R).functionField ↦ h.hom r)
      (show StructureSheaf.toStalk (R : Type) (genericPoint (Spec R)) =
        StructureSheaf.toStalk (R : Type) p ≫ (Spec R).presheaf.stalkSpecializes (genericPoint_specializes p) by
          dsimp only [StructureSheaf.toStalk]
          rw [Category.assoc]
          exact congrArg (fun z ↦ CommRingCat.ofHom (algebraMap _ _) ≫ z)
            ((structurePresheafInCommRingCat R).germ_stalkSpecializes (U := ⊤) (y := p) trivial (genericPoint_specializes p)).symm)
  let e := (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv
  let : IsDiscreteValuationRing (X.presheaf.stalk (j p)) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  let g := openFunctionEquiv j
  let h := IsLocalization.algEquiv (nonZeroDivisors R) (Spec R).functionField K
  change Ring.ordFrac (X.presheaf.stalk (j p)) x = (v.valuation K (h (g x)))⁻¹
  rw [← ordFrac_equiv e g (openFunctionEquiv_stalk j p), Ring.ordFrac_eq_valuation_inv,
    valuation_localization (S := S) v]
  exact congrArg Inv.inv (valuation_change_fractionField v h.toRingHom h.commutes (g x)).symm

end OggCES.J0.CompactWeil
