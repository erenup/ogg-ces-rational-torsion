import OggCES.GammaOneGoodFibrePoints
import OggCES.ProperGaloisPointDescent

/-! # Specialization of integral sections on the good Jacobian of X₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup AlgebraicCurve AlgebraicGeometry CategoryTheory IsLocalRing
open NeronModelInfra GoodReductionJacobian OggCES.J1.Cuspidal

variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "Rloc" => GaloisRep.ratLocalizedAt r
local notation "Cbar" => AlgebraicClosure ℚ

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Integral sections specialize by the same map as the Fourier divisor classes.
Properness makes the comparison independent of the extension over a valuation ring. -/
theorem exists_good_integral_specialization (good : ¬ r ∣ N) (A : ValuationSubring Cbar) (lies : A.LiesOverPrime r) :
    ∃ (J : Scheme.{0}) (f : J ⟶ Spec (CommRingCat.of Rloc)) (L : RelativeGroupLaw Rloc f)
      (ρ : Rloc →+* A) (_ : A.subtype.comp ρ = algebraMap Rloc Cbar)
      (pts : JOne N ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap Rloc Cbar))) f)
      (sp : Pic0 (ResidueField A) (qExpFunctionFieldC (ResidueField A) (Gamma1 N)) ≃
        SchemeHomOver (Spec.map (CommRingCat.ofHom ((residue A).comp ρ))) f),
      AbelianSchemePropertyBundle Rloc f ∧ L.IsCommutative ∧
      (∀ x y, pts (x+y) = L.mul _ (pts x) (pts y)) ∧
      (∀ (σ : GaloisGroup) x, (pts (σ • x)).1 =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (pts x).1) ∧
      ∀ (P : JOne N) (v : Spec (CommRingCat.of Rloc) ⟶ J), v ≫ f = 𝟙 _ →
        Spec.map (CommRingCat.ofHom (algebraMap Rloc Cbar)) ≫ v = (pts P).1 →
        Spec.map (CommRingCat.ofHom ((residue A).comp ρ)) ≫ v = (sp (reductionQExpModL A (Gamma1 N) P)).1 := by
  obtain ⟨J,f,L,ρ,eqρ,pts,sp,abelian,comm,addPts,gal,sections⟩ := exists_good_fibre_points good A lies
  let : IsProper f := abelian.proper
  let t := Spec.map (CommRingCat.ofHom (algebraMap Rloc Cbar))
  refine ⟨J,f,L,ρ,eqρ,pts,sp,abelian,comm,addPts,gal,?_⟩
  intro P v hv generic
  obtain ⟨s,hsη,hss⟩ := sections P
  let base := Spec.map (CommRingCat.ofHom ρ)
  let u := Spec.map (CommRingCat.ofHom A.subtype)
  have path : u ≫ base = t := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp,eqρ]
  have val : u ≫ base ≫ v = (pts P).1 := by rw [← Category.assoc,path,generic]
  have overV : (base ≫ v) ≫ f = base := by rw [Category.assoc,hv,Category.comp_id]
  have unique := OggCES.J0.proper_valuation_extension (R := ↥A) (k := Cbar) f base (pts P).1
    ((pts P).2.trans path.symm)
  have eqn : base ≫ v = s.1 := unique.unique ⟨val,overV⟩ ⟨hsη,s.2⟩
  calc
    _ = Spec.map (CommRingCat.ofHom (residue A)) ≫ base ≫ v := by
      rw [← Category.assoc,← Spec.map_comp]; rfl
    _ = _ := by rw [eqn,hss]

end OggCES.J1.GoodReduction
