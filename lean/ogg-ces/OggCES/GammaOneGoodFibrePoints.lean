import OggCES.GammaOneIntegralJacobian
import OggCES.GammaOneModelSpecialization
import Theorems.Thm_ModularCurve_exists_abelianSchemePropertyBundle_model_jH
import Theorems.Thm_ModularCurve_exists_finiteFlat_prolongation_pi_torsion_pic0_qExpFunctionField_of_not_dvd

/-! # A good model of J₁ with its generic and residue Fourier point maps -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup AlgebraicCurve AlgebraicGeometry CategoryTheory IsLocalRing
open NeronModelInfra GoodReductionJacobian OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad
open scoped MatrixGroups

private abbrev GenericPoints (Γ : Subgroup SL(2,ℤ)) :=
  Pic0 (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ Γ))

private abbrev ResiduePoints (Γ : Subgroup SL(2,ℤ)) (A : ValuationSubring (AlgebraicClosure ℚ)) :=
  Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) Γ)

variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "R" => GaloisRep.ratLocalizedAt r
local notation "C" => AlgebraicClosure ℚ

private def HasFourierModel (r : ℕ) (Γ : Subgroup SL(2,ℤ)) : Prop :=
  ∃ (J : Scheme.{0}) (f : J ⟶ Spec (CommRingCat.of (GaloisRep.ratLocalizedAt r))) (L : RelativeGroupLaw (GaloisRep.ratLocalizedAt r) f)
    (pts : GenericPoints Γ ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap (GaloisRep.ratLocalizedAt r) C))) f),
    AbelianSchemePropertyBundle (GaloisRep.ratLocalizedAt r) f ∧ L.IsCommutative ∧
    (∀ x y, pts (x+y) = L.mul _ (pts x) (pts y)) ∧
    (∀ (σ : GaloisGroup) x, (pts (σ • x)).1 = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (pts x).1) ∧
    ∀ (A : ValuationSubring C), A.LiesOverPrime r → ReductionInputsQExpModL A Γ →
      ∃ (a : Spec (CommRingCat.of ↥A) ⟶ Spec (CommRingCat.of (GaloisRep.ratLocalizedAt r)))
        (g : GenericPoints Γ ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom A.subtype) ≫ a) f)
        (s : ResiduePoints Γ A ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (residue A)) ≫ a) f),
        (∀ x, (g x).1 = (pts x).1) ∧
        (∀ x y, s (x+y) = L.mul _ (s x) (s y)) ∧
        ∀ x : GenericPoints Γ, ∃ v : SchemeHomOver a f,
          GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom A.subtype)) rfl v = g x ∧
          GoodReductionJacobian.schemeHomOverComp (Spec.map (CommRingCat.ofHom (residue A))) rfl v =
            s (reductionQExpModL A Γ x)

private theorem gammaOneModel (good : ¬ r ∣ N) : HasFourierModel r (Gamma1 N) := by
  rw [← GammaH_bot N]
  exact exists_abelianSchemePropertyBundle_model_jH N ⊥ r good

private theorem affineBase {S T : CommRingCat.{0}} (f : Spec S ⟶ Spec T) :
    ∃ ρ : T →+* S, f = Spec.map (CommRingCat.ofHom ρ) :=
  ⟨(Spec.preimage f).hom, (Spec.map_preimage f).symm⟩

private def reindex {B S X : Scheme.{0}} {a b : S ⟶ B} (e : a=b) (f : X ⟶ B) :
    SchemeHomOver a f ≃ SchemeHomOver b f :=
  Equiv.subtypeEquivRight (fun _ ↦ by rw [e])

/-- The actual generic Fourier Jacobian, its arithmetic Galois action and the
Fourier divisor-class reduction all arise on one good integral model. -/
theorem exists_good_fibre_points (good : ¬ r ∣ N) (A : ValuationSubring C) (lies : A.LiesOverPrime r) :
    ∃ (J : Scheme.{0}) (f : J ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
      (ρ : R →+* A) (_ : A.subtype.comp ρ = algebraMap R C)
      (pts : JOne N ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) f)
      (sp : Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 N)) ≃
        SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) f),
      AbelianSchemePropertyBundle R f ∧ L.IsCommutative ∧
      (∀ x y, pts (x+y) = L.mul _ (pts x) (pts y)) ∧
      (∀ (σ : GaloisGroup) x, (pts (σ • x)).1 =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (pts x).1) ∧
      (∀ x : JOne N, ∃ s : SchemeHomOver (Spec.map (CommRingCat.ofHom ρ)) f,
        Spec.map (CommRingCat.ofHom A.subtype) ≫ s.1 = (pts x).1 ∧
        Spec.map (CommRingCat.ofHom (residue A)) ≫ s.1 = (sp (reductionQExpModL A (Gamma1 N) x)).1) := by
  obtain ⟨J, f, L, pts, abelian, comm, add, gal, fibres⟩ := gammaOneModel good
  obtain ⟨base, g, s, same, _, lift⟩ := fibres A lies (D1_gamma1 N A good lies).2
  obtain ⟨ρ, hρ⟩ := affineBase base
  subst base
  let a := Spec.map (CommRingCat.ofHom ρ)
  let u := Spec.map (CommRingCat.ofHom A.subtype)
  let v := Spec.map (CommRingCat.ofHom (residue A))
  have triangle : u ≫ a = Spec.map (CommRingCat.ofHom (algebraMap R C)) :=
    (g 0).2.symm.trans ((congrArg (fun h ↦ h ≫ f) (same 0)).trans (pts 0).2)
  have compare : A.subtype.comp ρ = algebraMap R C := by
    have eqn : CommRingCat.ofHom (A.subtype.comp ρ) = CommRingCat.ofHom (algebraMap R C) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact triangle
    exact congrArg (fun h ↦ h.hom) eqn
  have eqv : v ≫ a = Spec.map (CommRingCat.ofHom ((residue A).comp ρ)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  let sp := s.trans (reindex eqv f)
  refine ⟨J, f, L, ρ, compare, pts, sp, abelian, comm, add, gal, ?_⟩
  intro x
  obtain ⟨b, generic, special⟩ := lift x
  exact ⟨b, (congrArg Subtype.val generic).trans (same x), congrArg Subtype.val special⟩

end OggCES.J1.GoodReduction
