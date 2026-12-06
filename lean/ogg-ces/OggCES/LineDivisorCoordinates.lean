import Theorems.Thm_AlgebraicCurve_CurveModel_exists_divisorClassMap
import Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor

/-! # Meromorphic coordinates for an invertible sheaf and its divisor class -/

noncomputable section
open AlgebraicGeometry AlgebraicCurve CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
namespace AlgebraicCurve.CurveModel
variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- A presentation of a line by rational functions in the given function
field. The sign convention is fixed by the order of every regular frame. -/
structure FrameCoordinates (M : CurveModel k F) (L : M.C.Modules) where
  divisor : Divisor k F
  value : ∀ U : M.C.Opens, Γ(L,U) →+ F
  restrict : ∀ (U V : M.C.Opens) (i : V ≤ U), Nonempty V → ∀ s : Γ(L,U),
    value V (L.presheaf.map (homOfLE i).op s) = value U s
  scalar : ∀ (U : M.C.Opens) [Nonempty U] (a : Γ(M.C,U)) (s : Γ(L,U)),
    value U (a • s) = M.ffEquiv.symm ((M.C.germToFunctionField U).hom a) * value U s
  injective : ∀ U : M.C.Opens, Nonempty U → Function.Injective (value U)
  order : ∀ (x : closedPoints M.C) (U : M.C.Opens) (s : Γ(L,U)), x.val ∈ U →
    Scheme.Modules.IsFrameOn s U → (M.placeOfPoint x).ord (value U s) = -divisor (M.placeOfPoint x)

theorem FrameCoordinates.value_frame_ne_zero {M : CurveModel k F} {L : M.C.Modules}
    (P : FrameCoordinates M L) {U : M.C.Opens} [Nonempty U] {s : Γ(L,U)} (hs : Scheme.Modules.IsFrameOn s U) :
    P.value U s ≠ 0 := by
  intro h
  have zero := P.injective U inferInstance (h.trans (map_zero (P.value U)).symm)
  have eqn := hs.smul_eq_zero_iff (W := U) le_rfl le_rfl (1:Γ(M.C,U))
  rw [zero,map_zero,smul_zero] at eqn
  exact one_ne_zero (eqn.mp rfl)

set_option backward.isDefEq.respectTransparency.types false in
/-- Identify the local ring of a closed point with its valuation ring in
the intrinsic function field after the prescribed identification of fields. -/
theorem range_stalk_transport (M : CurveModel k F) :
    let _ := M.functionFieldAlgebra
    ∀ (π : Place k F ≃ Place k M.C.functionField),
      (∀ v : Place k F, ((π v).toValuationSubring : Set M.C.functionField) = M.ffAlgEquiv '' (v.toValuationSubring : Set F)) →
      ∀ x : closedPoints M.C, (algebraMap (M.C.presheaf.stalk x.val) M.C.functionField).range =
        (π (M.placeOfPoint x)).toValuationSubring.toSubring := by
  intro alg π ring x
  have hs := congrArg (fun S : Subring F ↦ (S : Set F)) (M.range_stalk_eq x)
  apply SetLike.coe_injective
  change Set.range _ = ((π (M.placeOfPoint x)).toValuationSubring : Set M.C.functionField)
  change Set.range _ = ((M.placeOfPoint x).toValuationSubring : Set F) at hs
  rw [ring,← hs,← Set.range_comp]
  congr 1
  funext a
  exact (M.ffEquiv.apply_symm_apply _).symm

open P2MW.S_AlgebraicCurve_CurveModel_exists_divisorClassMap.DivisorClassMapGlue in
set_option backward.isDefEq.respectTransparency.types false in
/-- The same class map that computes point ideals also computes the
divisor of the meromorphic coordinates of each line. -/
theorem exists_classMap_frameCoordinates [IsAlgClosed k] [IsCurveOver k F] (M : CurveModel k F) :
    ∃ cl : M.C.Modules → Pic k F,
      (∀ L L', Scheme.Modules.IsInvertible L → Nonempty (L ≅ L') → cl L = cl L') ∧
      (∀ L L', Scheme.Modules.IsInvertible L → Scheme.Modules.IsInvertible L' →
        cl (L ⊗ L') = cl L + cl L') ∧ cl (𝟙_ _) = 0 ∧
      (∀ (P : {p : Spec (CommRingCat.of k) ⟶ M.C // p ≫ M.toBase = 𝟙 _}) (n : ℕ),
        cl ((P.val.ker^n).invModule) = QuotientAddGroup.mk (n • Finsupp.single (M.pointEquivPlace P) (1:ℤ)) ∧
        cl ((P.val.ker^n).module) = QuotientAddGroup.mk (-(n • Finsupp.single (M.pointEquivPlace P) (1:ℤ)))) ∧
      ∀ L : M.C.Modules, Scheme.Modules.IsInvertible L → ∃ c : FrameCoordinates M L, cl L = QuotientAddGroup.mk c.divisor := by
  classical
  let := M.functionFieldAlgebra
  obtain ⟨π,hrings,hord,_,_,_,hprincipal⟩ := exists_placeEquiv_ord_eq_and_ell_mapDomain_eq M.ffAlgEquiv
  have data (L : M.C.Modules) (hL : Scheme.Modules.IsInvertible L) :=
    Scheme.Modules.IsInvertible.exists_divisor_range_eq_lSpaceOn M.toBase L hL
  choose d v nat scalar inj ranges frame using data
  have pres (L : M.C.Modules) (hL : Scheme.Modules.IsInvertible L) : IsPresentation M.toBase L (d L hL) (v L hL) :=
    ⟨nat L hL,scalar L hL,inj L hL,ranges L hL⟩
  let cl : M.C.Modules → Pic k F := fun L ↦ if hL : Scheme.Modules.IsInvertible L then
    QuotientAddGroup.mk (Finsupp.mapDomain π.symm (d L hL)) else 0
  have eval (L : M.C.Modules) (hL : Scheme.Modules.IsInvertible L) :
      cl L = QuotientAddGroup.mk (Finsupp.mapDomain π.symm (d L hL)) := dif_pos hL
  have transport {D : Divisor k M.C.functionField} (h : Divisor.IsPrincipal D) :
      Finsupp.mapDomain π.symm D ∈ Divisor.principal (K := k) (F := F) :=
    isPrincipal_mapDomain_symm π hprincipal h
  refine ⟨cl,?_,?_,?_,?_,?_⟩
  · rintro L L' hL ⟨e⟩
    have hL' := isInvertible_of_iso e hL
    rw [eval L hL,eval L' hL',QuotientAddGroup.eq_iff_sub_mem,←Finsupp.mapDomain_sub]
    exact transport (IsPresentation.isPrincipal_sub_of_iso M.toBase e hL (pres L hL) (pres L' hL'))
  · intro L L' hL hL'
    rw [eval _ (hL.tensor hL'),eval L hL,eval L' hL',← QuotientAddGroup.mk_add,
      QuotientAddGroup.eq_iff_sub_mem,← Finsupp.mapDomain_add,← Finsupp.mapDomain_sub,← sub_sub]
    exact transport (IsPresentation.isPrincipal_tensor M.toBase hL hL' (pres L hL) (pres L' hL') (pres _ (hL.tensor hL')))
  · have hu : Scheme.Modules.IsInvertible (𝟙_ M.C.Modules) := Scheme.Modules.isInvertible_unit M.C
    rw [eval _ hu,QuotientAddGroup.eq_zero_iff]
    exact transport (IsPresentation.isPrincipal_of_unit M.toBase (pres _ hu))
  · intro P n
    have I := (Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := M.toBase) P.val P.property).pow n
    have inv := I.isInvertible_invModule
    have modl := I.isInvertible_module
    have hw := M.range_stalk_transport π hrings (pointEquivClosedPoint M.toBase P)
    obtain ⟨hp,hm⟩ := IsPresentation.isPrincipal_ker_pow M.toBase P.val P.property n (π (M.pointEquivPlace P)) hw
      (pres _ inv) (pres _ modl)
    constructor
    · rw [eval _ inv,QuotientAddGroup.eq_iff_sub_mem,←π.symm_apply_apply (M.pointEquivPlace P),
        ← mapDomain_nsmul_single,← Finsupp.mapDomain_sub]
      exact transport hp
    · rw [eval _ modl,QuotientAddGroup.eq_iff_sub_mem,←π.symm_apply_apply (M.pointEquivPlace P),
        ← mapDomain_nsmul_single,sub_neg_eq_add,← Finsupp.mapDomain_add]
      exact transport hm
  · intro L hL
    let val (U : M.C.Opens) := M.ffEquiv.symm.toAddMonoidHom.comp (v L hL U)
    refine ⟨⟨Finsupp.mapDomain π.symm (d L hL),val,?_,?_,?_,?_⟩,eval L hL⟩
    · intro U V i ne s
      exact congrArg M.ffEquiv.symm (nat L hL U V i ne s)
    · intro U ne a s
      change M.ffEquiv.symm (v L hL U (a • s)) = _ * M.ffEquiv.symm (v L hL U s)
      rw [scalar L hL U a s,map_mul]
      rfl
    · intro U ne
      exact M.ffEquiv.symm.injective.comp (inj L hL U ne)
    · intro x U s hx hs
      let w := M.placeOfPoint x
      have hv := frame L hL U s x.val hx x.property
        (fun W h _ m ↦ by obtain ⟨a,ha⟩ := (hs.bijective h h).surjective m; exact ⟨a,ha.symm⟩)
        (π w) (M.range_stalk_transport π hrings x)
      have hd : Finsupp.mapDomain π.symm (d L hL) w = d L hL (π w) := by
        simpa only [Equiv.symm_apply_apply] using Finsupp.mapDomain_apply π.symm.injective (d L hL) (π w)
      have ho := hord w (val U s)
      change (π w).ord (M.ffEquiv (M.ffEquiv.symm (v L hL U s))) = w.ord (val U s) at ho
      rw [RingEquiv.apply_symm_apply] at ho
      change w.ord (val U s) = -Finsupp.mapDomain π.symm (d L hL) w
      rw [←ho,hd,Place.ord,←hv,WithZero.log_exp]

end AlgebraicCurve.CurveModel
