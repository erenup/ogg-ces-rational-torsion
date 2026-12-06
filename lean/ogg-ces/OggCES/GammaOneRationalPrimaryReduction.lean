import OggCES.GammaOneIntegralSpecialization
import RelativeRationalGood
import Theorems.Thm_GaloisRep_isFractionRing_ratLocalizedAt
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
import Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
import Theorems.Thm_ModularCurve_JOne_smul_heckeOperatorOneBar_and_smul_diamondOneBar

/-! # Odd rational primary torsion specializes injectively on the actual J₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup AlgebraicGeometry AlgebraicCurve CategoryTheory IsLocalRing
open NeronModelInfra GoodReductionJacobian OggCES.AffineGroupReduction OggCES.J1.Cuspidal
local notation "C" => AlgebraicClosure ℚ
variable {N r ℓ : ℕ} [NeZero N] [Fact r.Prime]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- At a good prime r, reduction is faithful on rational ℓ-primary torsion
for every odd ℓ, including the residue characteristic. -/
theorem rational_primary_reduction_injective (good : ¬ r ∣ N) (A : ValuationSubring C)
    (lies : A.LiesOverPrime r) (prime : ℓ.Prime) (odd : 2 < ℓ)
    (x y : rationalJOne N) (hx : ∃ a : ℕ, ℓ^a • x.val = 0) (hy : ∃ b : ℕ, ℓ^b • y.val = 0)
    (red : reductionQExpModL A (Gamma1 N) x.val = reductionQExpModL A (Gamma1 N) y.val) : x = y := by
  let R := ↥(GaloisRep.ratLocalizedAt r)
  let : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  let := GaloisRep.isLocalization_ratLocalizedAt (p := r) Fact.out
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt r Fact.out
  let := GaloisRep.isFractionRing_ratLocalizedAt r
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : r.Prime) lies
  obtain ⟨J,f,L,ρ,eqρ,pts,sp,abelian,comm,addPts,gal,compare⟩ := exists_good_integral_specialization good A lies
  let : IsProper f := abelian.proper
  let : Smooth f := abelian.smooth
  obtain ⟨g,hg⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have finite := (L.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    comm abelian g ℓ prime.ne_zero).2.2.2.2.1
  let t := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let i := (residue A).comp ρ
  have gener : t = geometricGeneric (K := C) (R := R) := by
    rw [geometricGeneric,← Spec.map_comp]
    rfl
  apply Subtype.ext
  refine eq_of_relative_reduction r i t gener L comm ℓ prime odd finite pts addPts x.val y.val ?_ hx hy ?_
  · intro z pair σ
    have fix : σ • z = z := by
      rcases Set.mem_insert_iff.mp pair with eqn | eqn
      · rw [eqn]; exact x.property σ
      · rw [Set.mem_singleton_iff.mp eqn]; exact y.property σ
    exact (gal σ z).symm.trans (congrArg (fun P ↦ (pts P).1) fix)
  · intro a b ha hb ea eb
    exact (compare x.val a ha ea).trans ((congrArg (fun z ↦ (sp z).1) red).trans (compare y.val b hb eb).symm)

/-- The Hecke formula on all rational odd-primary points of J₁(N), with the
lower-right diamond convention and every good prime r. -/
theorem hecke_on_rational_odd_primary (good : r.Coprime N) (prime : ℓ.Prime) (odd : 2 < ℓ)
    (x : rationalJOne N) (primary : ∃ k : ℕ, ℓ^k • x.val = 0) :
    heckeOperatorOneBar N ⟨r,Fact.out⟩ x.val =
      Diamond.pointAction N (ZMod.unitOfCoprime r good) • x.val + r • x.val := by
  have rp := (Fact.out : r.Prime)
  let T := heckeOperatorOneBar N (⟨r,rp⟩ : Nat.Primes)
  let D := diamondOneBar N r
  have tr (σ : GaloisGroup) : σ • T x.val = T x.val :=
    ((JOne.smul_heckeOperatorOneBar_and_smul_diamondOneBar N σ).1 _ _).trans (congrArg T (x.property σ))
  have dr (σ : GaloisGroup) : σ • D x.val = D x.val :=
    ((JOne.smul_heckeOperatorOneBar_and_smul_diamondOneBar N σ).2 _ _).trans (congrArg D (x.property σ))
  let a : rationalJOne N := ⟨T x.val,tr⟩
  let b : rationalJOne N := ⟨D x.val + r • x.val,fun σ ↦ by
    rw [smul_add,dr,smul_comm σ r,x.property]⟩
  obtain ⟨k,hk⟩ := primary
  have ha : ℓ^k • a.val = 0 := by change ℓ^k • T x.val = 0; rw [← map_nsmul,hk,map_zero]
  have hb : ℓ^k • b.val = 0 := by
    change ℓ^k • (D x.val + r • x.val) = 0
    rw [nsmul_add,← map_nsmul,smul_comm (ℓ^k) r,hk,map_zero,smul_zero,add_zero]
  obtain ⟨A,σ,lies,_⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨r,rp⟩
  have after := reduction_hecke_rational good A lies x
  rw [jacobian_diamond] at after ⊢
  exact congrArg Subtype.val (rational_primary_reduction_injective (rp.coprime_iff_not_dvd.mp good) A lies
    prime odd a b ⟨k,ha⟩ ⟨k,hb⟩ after)

end OggCES.J1.GoodReduction

