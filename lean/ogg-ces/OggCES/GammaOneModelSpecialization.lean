/-
SPDX-License-Identifier: Apache-2.0
The specialization argument adapts B2Glue.sp_agreement in the FLT dependency pinned in lakefile.toml,
commit 6e837e75355538c7f80bab5b956861e86c4eacc2, to the Γ₁ Fourier field.
-/
import OggCES.GammaOneSpecialFibreRelation
import Theorems.Thm_ModularCurve_exists_pts_heckeRingAction_relJacobian_jZero_of_representsRelSubPic_of_ratCurveModel_of_abelJacobi
import Theorems.Thm_ModularCurve_placeReduction_unique_of_forall_mapDomain_eq_ord_gammaH_of_not_dvd

/-! # Comparison of specialization on integral sections and on Fourier divisor classes -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open IsLocalRing NeronModelInfra GoodReductionJacobian CongruenceSubgroup
open P2MW.S_ModularCurve_exists_pts_heckeRingAction_relJacobian_jZero_of_representsRelSubPic_of_ratCurveModel_of_abelJacobi.B2Glue
open scoped MatrixGroups

/-- Geometric specialization on the integral curve is the unique place map
satisfying the valuation identity for integral Fourier functions. -/
theorem place_specialization_eq {N r : ℕ} [NeZero N] [Fact r.Prime] (good : ¬ r ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (lies : A.LiesOverPrime r)
    (input : ReductionInputsQExpModL A (Gamma1 N))
    (s : Place (AlgebraicClosure ℚ) (x1FunctionFieldBar N) →
      Place (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 N)))
    (valid : IsPlaceReductionQExpModL A (Gamma1 N) s) : s = placeReductionQExpModL input := by
  have unique : ∀ Γ : Subgroup SL(2, ℤ), Γ = CohCarrier.GammaH N ⊥ →
      ∀ (i : ReductionInputsQExpModL A Γ) (a b), IsPlaceReductionQExpModL A Γ a →
      IsPlaceReductionQExpModL A Γ b → a=b := by
    rintro Γ rfl _ a b ha hb
    exact placeReduction_unique_of_forall_mapDomain_eq_ord_gammaH_of_not_dvd N ⊥ r good A lies a b ha.2 hb.2
  exact unique _ (GammaH_bot N).symm input s _ valid (isPlaceReductionQExpModL_placeReductionQExpModL input)

private abbrev specializableField (N : ℕ) :=
  laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (Gamma1 N))

private abbrev specializableJacobian (N : ℕ) :=
  Pic0 (AlgebraicClosure ℚ) (specializableField N)

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 1600000 in
/-- An integral lift of every geometric Jacobian point realizes both its generic value
and the canonical Fourier specialization. The normalization at the chosen section
fixes the maps on the divisor classes of individual point differences. -/
theorem jacobian_sections_specialize (p : ℕ) [NeZero p] (ℓ : ℕ) [Fact ℓ.Prime]
    {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of ↥(GaloisRep.ratLocalizedAt ℓ))) [IsProper c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of ↥(GaloisRep.ratLocalizedAt ℓ)))) c)
    (Mη : CurveModel (AlgebraicClosure ℚ) (specializableField p))
    (eη : Mη.C ⟶ pullback c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ))))) [IsIso eη]
    (heη : eη ≫ pullback.snd c _ = Mη.toBase)
    (A : ValuationSubring (AlgebraicClosure ℚ)) [IsAlgClosed (ResidueField ↥A)]
    (ρA : ↥(GaloisRep.ratLocalizedAt ℓ) →+* ↥A) (hρA : A.subtype.comp ρA = algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ))
    (Ms : CurveModel (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) (Gamma1 p)))
    (es : Ms.C ⟶ pullback c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA)))) [IsIso es]
    (hes : es ≫ pullback.snd c _ = Ms.toBase)
    (r : Place (AlgebraicClosure ℚ) (specializableField p) →
      Place (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) (Gamma1 p)))
    (hpt : ∀ (xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρA)) c)
      (x : {q : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _})
      (y : {q : Spec (CommRingCat.of (ResidueField ↥A)) ⟶ Ms.C // q ≫ Ms.toBase = 𝟙 _}),
      x.1 ≫ eη ≫ pullback.fst c _ = Spec.map (CommRingCat.ofHom A.subtype) ≫ xA.1 →
      y.1 ≫ es ≫ pullback.fst c _ = Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ xA.1 →
      Ms.pointEquivPlace y = r (Mη.pointEquivPlace x))
    (hinp : ReductionInputsQExpModL A (Gamma1 p))
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of ↥(GaloisRep.ratLocalizedAt ℓ))} (L : RelativeGroupLaw ↥(GaloisRep.ratLocalizedAt ℓ) f)
    (aj : SchemeHomOver c f) [IsCurveOver (AlgebraicClosure ℚ) (specializableField p)]
    [IsCurveOver (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) (Gamma1 p))]
    (pts : Pic0 (AlgebraicClosure ℚ) (specializableField p) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) f)
    (hadd : ∀ x y, pts (x + y) = L.mul _ (pts x) (pts y))
    (hnorm : ∀ (x s : {q : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _}),
      s.1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) = (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ ε.1 →
      ∃ D : Divisor.degZero (K := AlgebraicClosure ℚ) (F := specializableField p),
        (D : Divisor (AlgebraicClosure ℚ) (specializableField p)) =
          Finsupp.single (Mη.pointEquivPlace x) 1 - Finsupp.single (Mη.pointEquivPlace s) 1 ∧
        (pts (Pic0.mk D)).1 = x.1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ aj.1)
    (ptsκ : Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 p)) ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) f)
    (haddκ : ∀ x y, ptsκ (x + y) = L.mul _ (ptsκ x) (ptsκ y))
    (hnormκ : ∀ (x s : {q : Spec (CommRingCat.of (ResidueField ↥A)) ⟶ Ms.C // q ≫ Ms.toBase = 𝟙 _}),
      s.1 ≫ es ≫ pullback.fst c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) = (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ ε.1 →
      ∃ D : Divisor.degZero (K := ResidueField ↥A) (F := ↥(qExpFunctionFieldC (ResidueField ↥A) (Gamma1 p))),
        (D : Divisor (ResidueField ↥A) ↥(qExpFunctionFieldC (ResidueField ↥A) (Gamma1 p))) =
          Finsupp.single (Ms.pointEquivPlace x) 1 - Finsupp.single (Ms.pointEquivPlace s) 1 ∧
        (ptsκ (Pic0.mk D)).1 = x.1 ≫ es ≫ pullback.fst c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ aj.1)
    (ptsA : specializableJacobian p ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map (CommRingCat.ofHom ρA)) f)
    (hptsA : ∀ x, ptsA x = GoodReductionJacobian.schemeHomOverComp (𝟙 _)
      (by rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρA]) (pts x))
    (ptsSp : Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 p)) ≃
      SchemeHomOver (Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ Spec.map (CommRingCat.ofHom ρA)) f)
    (hptsSp : ∀ u, ptsSp u = GoodReductionJacobian.schemeHomOverComp (𝟙 _)
      (by rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) (ptsκ u))
    (hrr : r = placeReductionQExpModL hinp) :
    ∀ x : specializableJacobian p, ∃ xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρA)) f,
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom A.subtype)) rfl xA = ptsA x ∧
      GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (residue A))) rfl xA =
        ptsSp (reductionQExpModL A (Gamma1 p) x) := by
  have hsqA : (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) = Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map (CommRingCat.ofHom ρA) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρA]
  have hsq : (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) = Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ Spec.map (CommRingCat.ofHom ρA) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

  have hAadd : ∀ x y, ptsA (x + y) = L.mul _ (ptsA x) (ptsA y) := by
    intro x y; rw [hptsA, hptsA, hptsA, hadd, L.mul_natural]
  have hSadd : ∀ u v, ptsSp (u + v) = L.mul _ (ptsSp u) (ptsSp v) := by
    intro u v; rw [hptsSp, hptsSp, hptsSp, haddκ, L.mul_natural]
  have hA0 := pts_zero' L _ ptsA hAadd
  have hS0 := pts_zero' L _ ptsSp hSadd

  let S : AddSubgroup (specializableJacobian p) :=
    { carrier := {x | ∃ xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρA)) f,
        GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom A.subtype)) rfl xA = ptsA x ∧
        GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (residue ↥A))) rfl xA =
          ptsSp (reductionQExpModL A (Gamma1 p) x)}
      zero_mem' := ⟨L.one _, by rw [L.one_natural, hA0], by rw [L.one_natural, map_zero, hS0]⟩
      add_mem' := by
        rintro x y ⟨xA, hx1, hx2⟩ ⟨yA, hy1, hy2⟩
        exact ⟨L.mul _ xA yA, by rw [L.mul_natural, hx1, hy1, hAadd],
          by rw [L.mul_natural, hx2, hy2, map_add, hSadd]⟩
      neg_mem' := by
        rintro x ⟨xA, hx1, hx2⟩
        exact ⟨L.inv _ xA, by rw [inv_natural, hx1, pts_neg L _ ptsA hAadd hA0],
          by rw [inv_natural, hx2, map_neg, pts_neg L _ ptsSp hSadd hS0]⟩ }
  suffices hS : S = ⊤ by
    intro x
    have hx : x ∈ S := by rw [hS]; trivial
    exact hx

  have hinvη : inv eη ≫ Mη.toBase = pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) := by
    rw [IsIso.inv_comp_eq, heη]
  let toM : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) c →
      {q : Spec (CommRingCat.of (AlgebraicClosure ℚ)) ⟶ Mη.C // q ≫ Mη.toBase = 𝟙 _} :=
    fun y => ⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]) ≫ inv eη, by
      rw [Category.assoc, hinvη, pullback.lift_snd]⟩
  have htoM : ∀ (y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) c) {Z : Scheme.{0}} (k : X ⟶ Z),
      (toM y).1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ k = y.1 ≫ k := by
    intro y Z k
    show (pullback.lift y.1 (𝟙 _) _ ≫ inv eη) ≫ eη ≫ pullback.fst c _ ≫ k = y.1 ≫ k
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst_assoc]
  have htoM₀ : ∀ (y : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) c), (toM y).1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) = y.1 := by
    intro y
    simpa only [Category.comp_id] using htoM y (𝟙 X)
  let sη : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) c := ⟨(Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ ε.1, by rw [Category.assoc, ε.2, Category.comp_id]⟩
  let ofPlace : Place (AlgebraicClosure ℚ) (specializableField p) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) c :=
    fun v => ⟨(Mη.pointEquivPlace.symm v).1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))), by
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc eη, heη, ← Category.assoc,
        (Mη.pointEquivPlace.symm v).2, Category.id_comp]⟩
  have hplace_ofPlace : ∀ v, Mη.pointEquivPlace (toM (ofPlace v)) = v := by
    intro v
    have key : (toM (ofPlace v)).1 ≫ eη = (Mη.pointEquivPlace.symm v).1 ≫ eη := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]; exact htoM₀ (ofPlace v)
      · simp only [Category.assoc, heη, (Mη.pointEquivPlace.symm v).2]
        exact (toM (ofPlace v)).2
    have : toM (ofPlace v) = Mη.pointEquivPlace.symm v :=
      Subtype.ext (by simpa using congrArg (· ≫ inv eη) key)
    rw [this, Equiv.apply_symm_apply]

  have hinvs : inv es ≫ Ms.toBase = pullback.snd c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) := by
    rw [IsIso.inv_comp_eq, hes]
  let toMs : SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) c →
      {q : Spec (CommRingCat.of (ResidueField ↥A)) ⟶ Ms.C // q ≫ Ms.toBase = 𝟙 _} :=
    fun y => ⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]) ≫ inv es, by
      rw [Category.assoc, hinvs, pullback.lift_snd]⟩
  have htoMs : ∀ (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) c) {Z : Scheme.{0}} (k : X ⟶ Z),
      (toMs y).1 ≫ es ≫ pullback.fst c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ k = y.1 ≫ k := by
    intro y Z k
    show (pullback.lift y.1 (𝟙 _) _ ≫ inv es) ≫ es ≫ pullback.fst c _ ≫ k = y.1 ≫ k
    rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst_assoc]
  have htoMs₀ : ∀ (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) c), (toMs y).1 ≫ es ≫ pullback.fst c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) = y.1 := by
    intro y
    simpa only [Category.comp_id] using htoMs y (𝟙 X)

  let w₀ : Place (AlgebraicClosure ℚ) (specializableField p) := Mη.pointEquivPlace (toM sη)
  have hs_cond : (toM sη).1 ≫ eη ≫ pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) = (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ ε.1 := htoM₀ sη
  have hdeg1 : ∀ v : Place (AlgebraicClosure ℚ) (specializableField p), v.deg = 1 :=
    fun v => IsCurveOver.deg_eq_one_of_isAlgClosed v
  have hΔmem : ∀ v : Place (AlgebraicClosure ℚ) (specializableField p),
      Finsupp.single v (1 : ℤ) - Finsupp.single w₀ 1 ∈
        Divisor.degZero (K := AlgebraicClosure ℚ) (F := specializableField p) := by
    intro v
    rw [Divisor.mem_degZero, map_sub, Divisor.degree_single, Divisor.degree_single, hdeg1, hdeg1]
    simp
  let Δ : Place (AlgebraicClosure ℚ) (specializableField p) →
      Divisor.degZero (K := AlgebraicClosure ℚ) (F := specializableField p) := fun v => ⟨_, hΔmem v⟩

  have hex : ValuativeCriterion.Existence c := by
    have h := (UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed c) :
      (ValuativeCriterion.Existence ⊓ @QuasiCompact) c)
    exact h.1

  let sA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρA)) c :=
    ⟨Spec.map (CommRingCat.ofHom ρA) ≫ ε.1, by rw [Category.assoc, ε.2, Category.comp_id]⟩
  let sκX : SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) c := ⟨(Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ ε.1, by rw [Category.assoc, ε.2, Category.comp_id]⟩
  have hsκ_cond : (toMs sκX).1 ≫ es ≫ pullback.fst c (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) = (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ ε.1 := htoMs₀ sκX
  have hw₀r : Ms.pointEquivPlace (toMs sκX) = r w₀ := by
    apply hpt sA (toM sη) (toMs sκX)
    · rw [htoM₀]
      show (Spec.map (CommRingCat.ofHom (algebraMap ↥(GaloisRep.ratLocalizedAt ℓ) (AlgebraicClosure ℚ)))) ≫ ε.1 = Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map (CommRingCat.ofHom ρA) ≫ ε.1
      rw [← Category.assoc, ← hsqA]
    · rw [htoMs₀]
      show (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) ≫ ε.1 = Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ Spec.map (CommRingCat.ofHom ρA) ≫ ε.1
      rw [← Category.assoc, ← hsq]
  have hgen : ∀ v, Pic0.mk (Δ v) ∈ S := by
    intro v

    have hcomm : CommSq (ofPlace v).1 (Spec.map (CommRingCat.ofHom (algebraMap ↥A (AlgebraicClosure ℚ)))) c
        (Spec.map (CommRingCat.ofHom ρA)) := ⟨by
      rw [(ofPlace v).2, hsqA]; rfl⟩
    have hlift := hex (ValuativeCommSq.mk ↥A (AlgebraicClosure ℚ) (ofPlace v).1 (Spec.map (CommRingCat.ofHom ρA)) hcomm)
    let xt : SchemeHomOver (Spec.map (CommRingCat.ofHom ρA)) c := ⟨hcomm.lift, hcomm.fac_right⟩
    have hxt : Spec.map (CommRingCat.ofHom A.subtype) ≫ xt.1 = (ofPlace v).1 := hcomm.fac_left
    refine ⟨⟨xt.1 ≫ aj.1, by rw [Category.assoc, aj.2]; exact xt.2⟩, ?_, ?_⟩
    ·
      apply Subtype.ext
      show Spec.map (CommRingCat.ofHom A.subtype) ≫ xt.1 ≫ aj.1 = (ptsA (Pic0.mk (Δ v))).1
      rw [hptsA]
      show _ = 𝟙 _ ≫ (pts (Pic0.mk (Δ v))).1
      obtain ⟨D₁, hD₁, hpts₁⟩ := hnorm (toM (ofPlace v)) (toM sη) hs_cond
      rw [hplace_ofPlace] at hD₁
      have hΔ1 : Δ v = D₁ := Subtype.ext hD₁.symm
      rw [Category.id_comp, hΔ1, hpts₁, htoM, ← hxt, Category.assoc]
    ·
      apply Subtype.ext
      show Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ xt.1 ≫ aj.1 = (ptsSp (reductionQExpModL A (Gamma1 p) (Pic0.mk (Δ v)))).1
      rw [hptsSp]
      show _ = 𝟙 _ ≫ (ptsκ (reductionQExpModL A (Gamma1 p) (Pic0.mk (Δ v)))).1
      rw [Category.id_comp, reductionQExpModL_mk hinp]
      let yX : SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue ↥A).comp ρA))) c := ⟨Spec.map (CommRingCat.ofHom (residue ↥A)) ≫ xt.1, by
        rw [Category.assoc, xt.2, ← hsq]⟩
      obtain ⟨D', hD', hpts'⟩ := hnormκ (toMs yX) (toMs sκX) hsκ_cond
      have hy : Ms.pointEquivPlace (toMs yX) = r v := by
        have := hpt xt (toM (ofPlace v)) (toMs yX) (by rw [htoM₀, hxt]) (by rw [htoMs₀])
        rw [this, hplace_ofPlace]
      have hD'eq : D' = laurentReductionDegZero (placeReductionQExpModL hinp)
          (isPlaceReductionQExpModL_placeReductionQExpModL hinp).1 (Δ v) := by
        apply Subtype.ext
        rw [hD', coe_laurentReductionDegZero, hy, hw₀r, hrr]
        show _ = Finsupp.mapDomain _ (Finsupp.single v (1 : ℤ) - Finsupp.single w₀ 1)
        rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      rw [← hD'eq, hpts', htoMs, Category.assoc]

  rw [eq_top_iff, ← pic0_closure_eq_top w₀ Δ (fun v => rfl)]
  exact (AddSubgroup.closure_le S).mpr (by rintro _ ⟨v, rfl⟩; exact hgen v)

end OggCES.J1.GoodReduction
