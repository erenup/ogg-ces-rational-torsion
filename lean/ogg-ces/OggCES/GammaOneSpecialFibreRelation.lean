import OggCES.GammaOneGoodReductionTorsion
import Theorems.Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime

/-! # Eichler–Shimura after reduction of rational points of J₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad

variable {N r : ℕ} [NeZero N] [Fact r.Prime]

/-- At every place above a good prime r the Hecke polynomial, with arithmetic
Frobenius and the diamond on X₁(N), vanishes after reduction on every
geometric Jacobian point. -/
theorem reduction_frobenius_quadratic (good : ¬ r ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ))
    (lies : A.LiesOverPrime r) (σ : GaloisGroup) (frob : A.IsFrobeniusAt σ r) (x : JOne N) :
    reductionQExpModL A (Gamma1 N)
      (diamondOneBar N r (σ • σ • x) - heckeOperatorOneBar N ⟨r,Fact.out⟩ (σ • x) + r • x) = 0 := by
  let : CharP (IsLocalRing.ResidueField A) r := A.charP_residueField_of_liesOverPrime_def Fact.out lies
  obtain ⟨curve,red⟩ := D1_gamma1 N A good lies
  exact map_quadratic_eq_zero (reductionQExpModL A (Gamma1 N)) (σ • ·)
    (heckeOperatorOneBar N ⟨r,Fact.out⟩) (diamondOneBar N r)
    (qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) (Gamma1 N) r)
    (qExpFrobeniusPullbackModL (IsLocalRing.ResidueField A) (Gamma1 N) r) r
    (smul_diamondOneBar N r σ) (D2_gamma1 N A good lies red σ frob)
    (reductionQExpModL_gamma1_heckeOperatorOneBar N good A lies (heckeDiamondInputsAll N) red)
    (qExpFrobeniusPullbackModL_qExpFrobeniusPushforwardModL_of_transcendental
      (IsLocalRing.ResidueField A) (Gamma1 N) curve) x

/-- On a rational point, reduction of Tᵣ equals reduction of the diamond
plus multiplication by r, including on the r-primary subgroup. -/
theorem reduction_hecke_rational (good : r.Coprime N) (A : ValuationSubring (AlgebraicClosure ℚ))
    (lies : A.LiesOverPrime r) (x : rationalJOne N) :
    reductionQExpModL A (Gamma1 N) (heckeOperatorOneBar N ⟨r,Fact.out⟩ x.val) =
      reductionQExpModL A (Gamma1 N) (Diamond.pointAction N (ZMod.unitOfCoprime r good) • x.val + r • x.val) := by
  have prime := (Fact.out : r.Prime)
  obtain ⟨σ,frob⟩ := ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime prime A lies
  have h := reduction_frobenius_quadratic (prime.coprime_iff_not_dvd.mp good) A lies σ frob x.val
  simp only [x.property σ] at h
  let ρ : JOne N →+ _ := reductionQExpModL A (Gamma1 N)
  let T := heckeOperatorOneBar N (⟨r,prime⟩ : Nat.Primes) x.val
  let D := diamondOneBar N r x.val
  change ρ (D - T + r • x.val) = 0 at h
  rw [map_add,map_sub,map_nsmul] at h
  rw [jacobian_diamond]
  change ρ T = ρ (D + r • x.val)
  rw [map_add,map_nsmul]
  apply sub_eq_zero.mp
  calc
    _ = -(ρ D - ρ T + r • ρ x.val) := by abel
    _ = 0 := by rw [h,neg_zero]

end OggCES.J1.GoodReduction

