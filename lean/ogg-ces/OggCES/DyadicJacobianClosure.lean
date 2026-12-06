import OggCES.DyadicIntegralTwoSection

/-! # Multiplicative two-torsion on the good integral model of the modular Jacobian -/

noncomputable section
local prefix:max "↧" => CommRingCat.of
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj GrpObj
open scoped MonObj
open OggCES.AffineGroupReduction OggCES.DyadicClosure

namespace ModularCurve
open IsLocalRing JZeroNeronObjectAtP

/-- Specializing an integral section of the level model computes the given
reduction on divisor classes of the actual modular Jacobian. -/
theorem jZero_integral_section_specializes (N p : ℕ) [NeZero N] [Fact p.Prime] [NeZero p]
    (hN : ¬ p ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p] (M : LevelModel N p A) (hJ : M.toLevelData.IsJacobian)
    (v : Spec ↧(baseRing p) ⟶ M.D₀.P) (hv : v ≫ M.D₀.toBase = 𝟙 _)
    (z : JZero N) (gen : genPt p ≫ v = (M.pts z).1) :
    Spec.map (CommRingCat.ofHom M.toκ) ≫ v = (M.toLevelData.ptsSp (reductionModL A N z)).1 := by
  let b : SchemeHomOver (Spec.map (CommRingCat.ofHom M.ρ)) M.D₀.toBase :=
    ⟨M.σA ≫ v, by rw [Category.assoc, hv, Category.comp_id]⟩
  have hb : barPt A ≫ b.1 = (M.pts z).1 := by
    change barPt A ≫ M.σA ≫ v = _
    rw [← Category.assoc, M.barPt_σA, gen]
  have rr := LevelModel.ptsSp_symm_schemeHomOverComp_resPt_eq_reductionModL N p hN A hA M hJ z b hb
  have eqn := congrArg (fun q ↦ (M.toLevelData.ptsSp q).1) rr
  rw [Equiv.apply_symm_apply] at eqn
  have overResidue : Spec.map (CommRingCat.ofHom M.toκ) ≫ v = resPt A ≫ M.σA ≫ v := by
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  exact overResidue.trans eqn

/-- At odd level a nonzero rational torsion point specializing to zero cuts
out a finite flat multiplicative subgroup in the integral Jacobian's two-torsion.
Its two geometric generic points are the identity and the original point. -/
theorem jZero_mu_two_closure_of_reduction_eq_zero (N : ℕ) [NeZero N] (hN : ¬ 2 ∣ N)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2)
    [CharP (ResidueField A) 2] (z : JZero N) (nz : z ≠ 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ M : LevelModel N 2 A, M.toLevelData.IsJacobian ∧
      ∃ p : M.law.torsionSubset (affineBase (baseRing 2) (baseRing 2)) 2,
        genPt 2 ≫ p.val.1 = (M.pts z).1 ∧ HasMuTwoClosure (AlgebraicClosure ℚ) M.law p.val := by
  let := GaloisRep.isLocalization_ratLocalizedAt (p := 2) Nat.prime_two
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  let := GaloisRep.isFractionRing_ratLocalizedAt 2
  obtain ⟨M, hJ, _, pr, _⟩ := exists_levelModel_isJacobian N 2 hN A hA
  let L := M.law
  have hc : L.IsCommutative := hJ.2.1
  obtain ⟨g, hg⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have mult := (L.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    hc hJ.1 g 2 (by decide)).2.2.2.2
  have gen : genPt 2 = geometricGeneric (K := AlgebraicClosure ℚ) (R := baseRing 2) := by
    rw [geometricGeneric, genPt, ← Spec.map_comp]
    rfl
  have kill := jZero_two_nsmul_eq_zero_of_reduction_eq_zero N hN A hA z fixed torsion red
  obtain ⟨p, hp, hne⟩ := OggCES.DyadicClosure.rational_integral_two_section L _ gen M.pts hJ.2.2.1 z kill nz
    (fun σ ↦ (hJ.2.2.2.1 σ z).symm.trans (congrArg (fun v ↦ (M.pts v).1) (fixed σ)))
  refine ⟨M, hJ, p, hp, ?_⟩
  let := M.toκ.toAlgebra
  let t := affineBase (baseRing 2) (ResidueField A)
  have redPt (v : SchemeHomOver (affineBase (baseRing 2) (baseRing 2)) M.D₀.toBase)
      (w : JZero N) (hw : genPt 2 ≫ v.1 = (M.pts w).1) :=
    jZero_integral_section_specializes N 2 hN A hA M hJ v.1
      (v.2.trans OggCES.DyadicClosure.affineBase_self) w hw
  have e0 := OggCES.DyadicClosure.identity_point L (genPt 2) M.pts hJ.2.2.1
  have g0 := (OggCES.DyadicClosure.identity_pullback L (genPt 2)).trans (congrArg Subtype.val e0.symm)
  have compare := (redPt p.val z hp).trans ((congrArg (fun v ↦ (M.toLevelData.ptsSp v).1)
    (red.trans (map_zero (reductionModL A N)).symm)).trans (redPt (L.one _) 0 g0).symm)
  have hred : t ≫ p.val.1 = (L.one t).1 := compare.trans (OggCES.DyadicClosure.identity_pullback L t)
  exact hasMuTwoClosure_of_reduction ℚ (AlgebraicClosure ℚ) (ResidueField A)
    (GaloisRep.ratLocalizedAt.maximalIdeal_eq_span_natCast 2 Nat.prime_two)
    hc mult.1 mult.2.1 p hne hred

end ModularCurve

