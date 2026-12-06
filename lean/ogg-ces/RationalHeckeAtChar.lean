/-
SPDX-License-Identifier: Apache-2.0
Uses the FLT dependency pinned in lakefile.toml, commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
-/
import RelativeRationalGood
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Theorems.Thm_ModularCurve_heckeOperatorsCommuteBar
import Theorems.Thm_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_GaloisRep_RatLocalizedAtResidue
import Theorems.Thm_GaloisRep_isDiscreteValuationRing_ratLocalizedAt
import Theorems.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
import Theorems.Thm_ModularCurve_JZeroNeronObjectAtP_exists_levelModel_isJacobian
import Theorems.Thm_ModularCurve_JZeroNeronObjectAtP_LevelModel_ptsSp_symm_schemeHomOverComp_resPt_eq_reductionModL
import Theorems.Thm_ModularCurve_frobenius_frobenius_sub_heckeOperatorModL_frobenius_add_smul_eq_zero
import Theorems.Thm_ModularCurve_reductionModL_smul_of_isFrobeniusAt
import Theorems.Thm_ModularCurve_reductionModL_heckeOperatorBar
import Theorems.Thm_ModularCurve_reductionInputsModL_of_not_dvd

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace ModularCurve
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian IsLocalRing
open OggCES.AffineGroupReduction JZeroNeronObjectAtP

/-- Reduction of the actual modular Jacobian over the local integers is faithful
on Galois-fixed primary torsion, including in the residue characteristic. -/
theorem jZero_reduction_injective_primary_fixed (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hpN : ¬ p ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [CharP (ResidueField A) p] (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    (z w : JZero N) (fixed : ∀ x ∈ ({z,w} : Set _), ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      σ • x = x) (hz : ∃ a : ℕ, ℓ^a • z = 0) (hw : ∃ b : ℕ, ℓ^b • w = 0)
    (red : reductionModL A N z = reductionModL A N w) : z = w := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let := GaloisRep.isLocalization_ratLocalizedAt (p := p) Fact.out
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt p Fact.out
  let := GaloisRep.isFractionRing_ratLocalizedAt p
  obtain ⟨M,hJ,sm,pr,_⟩ := JZeroNeronObjectAtP.exists_levelModel_isJacobian N p hpN A hA
  let θ := M.law
  have com : θ.IsCommutative := hJ.2.1
  obtain ⟨g,hg⟩ := θ.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have fin := (θ.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    com hJ.1 g ℓ hℓ.ne_zero).2.2.2.2.1
  have gen : genPt p = geometricGeneric (K := AlgebraicClosure ℚ) (R := baseRing p) := by
    rw [geometricGeneric, genPt, ← Spec.map_comp]
    rfl
  refine eq_of_relative_reduction p M.toκ (genPt p) gen θ com ℓ hℓ odd fin M.pts hJ.2.2.1 z w ?_ hz hw ?_
  · intro v hv σ
    exact (hJ.2.2.2.1 σ v).symm.trans (congrArg (fun t => (M.pts t).1) (fixed v hv σ))
  · intro x y hxf hyf hx hy
    let b (v : Spec (CommRingCat.of (baseRing p)) ⟶ M.D₀.P) (hv : v ≫ M.D₀.toBase = 𝟙 _) :
        SchemeHomOver (Spec.map (CommRingCat.ofHom M.ρ)) M.D₀.toBase :=
      ⟨M.σA ≫ v, by rw [Category.assoc, hv, Category.comp_id]⟩
    have calcRed (v : Spec (CommRingCat.of (baseRing p)) ⟶ M.D₀.P) (hv : v ≫ M.D₀.toBase = 𝟙 _)
        (q : JZero N) (hq : genPt p ≫ v = (M.pts q).1) :
        Spec.map (CommRingCat.ofHom M.toκ) ≫ v = (M.toLevelData.ptsSp (reductionModL A N q)).1 := by
      have gg : barPt A ≫ (b v hv).1 = (M.pts q).1 := by
        change barPt A ≫ M.σA ≫ v = _
        rw [← Category.assoc, M.barPt_σA, hq]
      have rr := LevelModel.ptsSp_symm_schemeHomOverComp_resPt_eq_reductionModL N p hpN A hA M hJ q (b v hv) gg
      have rrv := congrArg (fun t => (M.toLevelData.ptsSp t).1) rr
      rw [Equiv.apply_symm_apply] at rrv
      calc
        _ = resPt A ≫ M.σA ≫ v := by rw [← Category.assoc, ← Spec.map_comp]; rfl
        _ = _ := rrv
    exact (calcRed x hxf z hx).trans ((congrArg (fun v => (M.toLevelData.ptsSp v).1) red).trans
      (calcRed y hyf w hy).symm)

/-- At every good prime the Hecke endomorphism of the geometric Jacobian is p+1
on odd-primary torsion fixed by the entire rational Galois group. -/
theorem heckeOperatorBar_galois_fixed_primary (N : ℕ) [NeZero N] (p : Nat.Primes)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (odd : 2 < ℓ) (hpN : ¬ (p : ℕ) ∣ N)
    (x : JZero N) (k : ℕ) (hx : ℓ ^ k • x = 0)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • x = x) :
    heckeOperatorBar N p x = ((p : ℕ) + 1) • x := by
  rcases p with ⟨q,hq⟩
  change heckeOperatorBar N ⟨q,hq⟩ x = (q+1) • x
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨A,σ,hA,hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q,hq⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def hq hA
  let inputs := reductionInputsModL_of_not_dvd N hpN A hA
  let := heckeModuleBar N
  let := smulCommClass_JZero_of_heckeOperatorsCommuteBar N (heckeOperatorsCommuteBar N)
  have fx : ∀ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      τ • heckeOperatorBar N ⟨q,hq⟩ x = heckeOperatorBar N ⟨q,hq⟩ x := by
    intro τ
    rw [← heckeModuleBar_heckeGen_smul (heckeOperatorsCommuteBar N), smul_comm τ, fixed]
  apply jZero_reduction_injective_primary_fixed N q hpN A hA ℓ hℓ odd
  · intro y hy τ
    rcases Set.mem_insert_iff.mp hy with e | e
    · subst y
      exact fx τ
    · obtain rfl := Set.mem_singleton_iff.mp e
      exact ((DistribSMul.toAddMonoidHom (JZero N) τ).map_nsmul (q+1) x).trans
        (congrArg ((q+1) • ·) (fixed τ))
  · exact ⟨k, by rw [← map_nsmul, hx, map_zero]⟩
  · exact ⟨k, by rw [smul_comm (ℓ^k) (q + 1), hx, smul_zero]⟩
  · have F := reductionModL_smul_of_isFrobeniusAt N A inputs σ hσ x
    rw [fixed] at F
    have ES := frobenius_frobenius_sub_heckeOperatorModL_frobenius_add_smul_eq_zero
      (ResidueField A) N hpN (reductionModL A N x)
    rw [← F, ← F] at ES
    rw [reductionModL_heckeOperatorBar N hpN A hA inputs, map_nsmul, add_smul, one_smul]
    let y := reductionModL A N x
    let t := heckeOperatorModL (ResidueField A) N q y
    change t = q • y + y
    calc
      t = t + (y - t + q • y) := by rw [show y - t + q • y = 0 from ES, add_zero]
      _ = q • y + y := by abel

#print axioms jZero_reduction_injective_primary_fixed
#print axioms heckeOperatorBar_galois_fixed_primary

end ModularCurve
