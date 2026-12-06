import OggCES.GammaOneNormalizedPicard
import OggCES.GammaOnePinnedSpecialFibre
import OggCES.GammaOneIntegralSpecialization
import Theorems.Thm_ModularCurve_isCurveOver_qExpFunctionFieldC_of_isAlgClosed

/-! # Specialization for the normalized relative Picard functor of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve ModularCurve
open NeronModelInfra GoodReductionJacobian IsLocalRing CongruenceSubgroup OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad
local prefix:max "↧" => CommRingCat.of
variable {N r : ℕ} [NeZero N] [Fact r.Prime]

private def reindexPoints {B S X : Scheme.{0}} {a b : S ⟶ B} (eqn : a=b) (f : X ⟶ B) :
    SchemeHomOver a f ≃ SchemeHomOver b f := Equiv.subtypeEquivRight (fun _ ↦ by rw [eqn])

/-- The field on the residue fibre is the good Fourier curve field, including
at two. Its degree theory comes from a perfect field and the finite j-map. -/
theorem residue_curve_field (A : ValuationSubring (AlgebraicClosure ℚ)) :
    IsCurveOver (ResidueField A) ↥(qExpFunctionFieldC (ResidueField A) (Gamma1 N)) := by
  apply isCurveOver_qExpFunctionFieldC_of_isAlgClosed
  rw [Gamma1_mem]
  simp [ModularGroup.T]

private theorem reindex_at_identity {B S J : Scheme.{0}} {a b : S ⟶ B} (path : b = a) (f : J ⟶ B)
    {T : Type} (pts : T ≃ SchemeHomOver a f) (x : T) :
    (pts.trans (reindexPoints path.symm f)) x =
      GoodReductionJacobian.schemeHomOverComp (𝟙 _) ((Category.id_comp a).trans path.symm) (pts x) := by
  apply Subtype.ext
  exact (Category.id_comp _).symm

private theorem reindex_value {B S J : Scheme.{0}} {a b : S ⟶ B} (path : b=a) (f : J ⟶ B)
    {T : Type} (pts : T ≃ SchemeHomOver a f) (x : T) :
    ((pts.trans (reindexPoints path.symm f)) x).1 = (pts x).1 := rfl

private theorem value_of_lift {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    {J B S : Scheme.{0}} (f : J ⟶ B) [IsProper f] (a : Spec ↧R ⟶ B)
    (s : S ⟶ Spec ↧R) (v : B ⟶ J) (hv : v ≫ f = 𝟙 _)
    (u : SchemeHomOver a f)
    (same : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ a ≫ v =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ u.1) :
    (s ≫ a) ≫ v = s ≫ u.1 := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have baseEq : (a ≫ v) ≫ f = a := by rw [Category.assoc,hv,Category.comp_id]
  have ubase : (i ≫ u.1) ≫ f = i ≫ a := by rw [Category.assoc,u.2]
  have eqn : a ≫ v = u.1 := (OggCES.J0.proper_valuation_extension (R:=R) (k:=K) f a (i ≫ u.1) ubase).unique
    ⟨same,baseEq⟩ ⟨rfl,u.2⟩
  rw [Category.assoc,eqn]

variable (good : ¬ r ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (lies : A.LiesOverPrime r)
variable {J : Scheme.{0}} {f : J ⟶ Spec ↧(GaloisRep.ratLocalizedAt r)} {L : RelativeGroupLaw (GaloisRep.ratLocalizedAt r) f}

set_option maxHeartbeats 650000 in
private theorem normalized_lift {X : Scheme.{0}} (curve : X ⟶ Spec ↧(GaloisRep.ratLocalizedAt r))
    [IsProper curve] (marked : SchemeHomOver (𝟙 _) curve) {aj : SchemeHomOver curve f}
    (M : CurveModel (AlgebraicClosure ℚ) (x1FunctionFieldBar N)) (e : M.C ⟶ pullback curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))))
    [IsIso e] (overM : e ≫ pullback.snd curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) = M.toBase)
    (ρ : (GaloisRep.ratLocalizedAt r) →+* A) (overρ : A.subtype.comp ρ = algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)) (S : CurveModel (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 N)))
    (e₀ : S.C ⟶ pullback curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ)))) [IsIso e₀]
    (overS : e₀ ≫ pullback.snd curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = S.toBase)
    (places : ∀ (xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) curve)
      (x : {q : Spec ↧(AlgebraicClosure ℚ) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
      (y : {q : Spec ↧(ResidueField A) ⟶ S.C // q ≫ S.toBase = 𝟙 _}),
      x.1 ≫ e ≫ pullback.fst curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) = Spec.map (CommRingCat.ofHom A.subtype) ≫ xA.1 →
      y.1 ≫ e₀ ≫ pullback.fst curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = Spec.map (CommRingCat.ofHom (residue A)) ≫ xA.1 →
      S.pointEquivPlace y = placeReductionQExpModL (D1_gamma1 N A good lies).2 (M.pointEquivPlace x))
    (gen : AbelJacobiPointMap marked L aj (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) M e)
    (sp : AbelJacobiPointMap marked L aj (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) S e₀)
    [IsCurveOver (AlgebraicClosure ℚ) ↥(laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (Gamma1 N)))]
    [IsCurveOver (ResidueField A) ↥(qExpFunctionFieldC (ResidueField A) (Gamma1 N))] (P : JOne N) :
    ∃ u : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) f,
      Spec.map (CommRingCat.ofHom A.subtype) ≫ u.1 = (gen.equiv P).1 ∧
      Spec.map (CommRingCat.ofHom (residue A)) ≫ u.1 = (sp.equiv (reductionQExpModL A (Gamma1 N) P)).1 := by
  have hη : Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ))) := by
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,overρ]
  have hκ : Spec.map (CommRingCat.ofHom (residue A)) ≫ Spec.map (CommRingCat.ofHom ρ) =
      Spec.map (CommRingCat.ofHom ((residue A).comp ρ)) := by rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  let input := (D1_gamma1 N A good lies).2
  obtain ⟨u,ug,us⟩ := jacobian_sections_specialize N r curve marked M e overM A ρ overρ S e₀ overS
    (placeReductionQExpModL input) places input L aj gen.equiv gen.add gen.difference sp.equiv sp.add sp.difference
    (gen.equiv.trans (reindexPoints hη.symm f)) (reindex_at_identity hη f gen.equiv)
    (sp.equiv.trans (reindexPoints hκ.symm f)) (reindex_at_identity hκ f sp.equiv) rfl P
  exact ⟨u,(congrArg Subtype.val ug).trans (reindex_value hη f gen.equiv P),
    (congrArg Subtype.val us).trans (reindex_value hκ f sp.equiv _)⟩

set_option maxHeartbeats 650000 in
/-- For the same normalized marking on the chosen good curve fibres, the
specialization of each integral section agrees with the Fourier reduction
of its generic divisor class. -/
theorem specialize_normalized_section {X : Scheme.{0}} (curve : X ⟶ Spec ↧(GaloisRep.ratLocalizedAt r))
    [IsProper curve] (marked : SchemeHomOver (𝟙 _) curve) {aj : SchemeHomOver curve f}
    (M : CurveModel (AlgebraicClosure ℚ) (x1FunctionFieldBar N)) (e : M.C ⟶ pullback curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))))
    [IsIso e] (overM : e ≫ pullback.snd curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) = M.toBase)
    (ρ : (GaloisRep.ratLocalizedAt r) →+* A) (overρ : A.subtype.comp ρ = algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)) (S : CurveModel (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 N)))
    (e₀ : S.C ⟶ pullback curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ)))) [IsIso e₀]
    (overS : e₀ ≫ pullback.snd curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = S.toBase)
    (places : ∀ (xA : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) curve)
      (x : {q : Spec ↧(AlgebraicClosure ℚ) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
      (y : {q : Spec ↧(ResidueField A) ⟶ S.C // q ≫ S.toBase = 𝟙 _}),
      x.1 ≫ e ≫ pullback.fst curve (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) = Spec.map (CommRingCat.ofHom A.subtype) ≫ xA.1 →
      y.1 ≫ e₀ ≫ pullback.fst curve (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) = Spec.map (CommRingCat.ofHom (residue A)) ≫ xA.1 →
      S.pointEquivPlace y = placeReductionQExpModL (D1_gamma1 N A good lies).2 (M.pointEquivPlace x))
    (gen : AbelJacobiPointMap marked L aj (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) M e)
    (sp : AbelJacobiPointMap marked L aj (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) S e₀)
    [IsProper f] (P : JOne N) (v : Spec ↧(GaloisRep.ratLocalizedAt r) ⟶ J) (hv : v ≫ f = 𝟙 _) (hgen : (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ)))) ≫ v = (gen.equiv P).1) :
    Spec.map (CommRingCat.ofHom ((residue A).comp ρ)) ≫ v = (sp.equiv (reductionQExpModL A (Gamma1 N) P)).1 := by
  let : IsCurveOver (AlgebraicClosure ℚ) ↥(laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (Gamma1 N))) :=
    isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 (AlgebraicClosure ℚ) N
  let := residue_curve_field (N:=N) A
  obtain ⟨u,hg,hs⟩ := normalized_lift good A lies curve marked M e overM ρ overρ S e₀ overS places gen sp P
  let a := Spec.map (CommRingCat.ofHom ρ)
  let i := Spec.map (CommRingCat.ofHom A.subtype)
  let s := Spec.map (CommRingCat.ofHom (residue A))
  have path : i ≫ a = Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) (AlgebraicClosure ℚ))) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,overρ]
  have same : i ≫ a ≫ v = i ≫ u.1 := by rw [← Category.assoc,path,hgen,hg]
  have localEq := value_of_lift (R:=↥A) (K:=AlgebraicClosure ℚ) f a s v hv u same
  calc
    _ = (s ≫ a) ≫ v := by rw [CommRingCat.ofHom_comp,Spec.map_comp]
    _ = _ := localEq.trans hs

end OggCES.J1.GoodReduction
