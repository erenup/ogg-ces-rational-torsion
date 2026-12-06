import OggCES.GammaOneRationalPrimaryReduction
import OggCES.DyadicJacobianReduction

/-! # The dyadic torsion kernel of the rational Jacobian of X₁ at good reduction -/

noncomputable section

namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup AlgebraicGeometry AlgebraicCurve CategoryTheory IsLocalRing
open NeronModelInfra GoodReductionJacobian OggCES.AffineGroupReduction OggCES.J1.Cuspidal
local notation "C" => AlgebraicClosure ℚ

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- At every odd level the kernel of specialization at two, on the actual
rational torsion of J₁(N), is killed by two. -/
theorem dyadic_torsion_kernel {N : ℕ} [NeZero N] (good : ¬ 2 ∣ N) (A : ValuationSubring C)
    (lies : A.LiesOverPrime 2) (x : rationalJOne N) (finiteOrder : IsOfFinAddOrder x.val)
    (red : reductionQExpModL A (Gamma1 N) x.val = 0) : (2:ℕ) • x.val = 0 := by
  let R := ↥(GaloisRep.ratLocalizedAt 2)
  let := GaloisRep.isLocalization_ratLocalizedAt (p:=2) Nat.prime_two
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  let := GaloisRep.isFractionRing_ratLocalizedAt 2
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def Nat.prime_two lies
  obtain ⟨n,pos,kill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp finiteOrder
  obtain ⟨J,f,L,ρ,_,pts,sp,abelian,comm,addPts,gal,compare⟩ := exists_good_integral_specialization good A lies
  let : IsProper f := abelian.proper
  let : Smooth f := abelian.smooth
  obtain ⟨g,_⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have finite := (L.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    comm abelian g n pos.ne').2.2.2.2.1
  let t := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have gener : t = geometricGeneric (K:=C) (R:=R) := by
    rw [geometricGeneric,← Spec.map_comp]; rfl
  have hm : maximalIdeal R = Ideal.span {(2:R)} := GaloisRep.ratLocalizedAt.maximalIdeal_eq_span_natCast 2 Nat.prime_two
  suffices h : (2:ℕ) • x.val = 2 • (0:JOne N) by simpa only [nsmul_zero] using h
  refine relative_double_eq ((residue A).comp ρ) t gener hm (by norm_num) L comm n pos finite pts addPts
    x.val 0 ?_ kill (nsmul_zero _) ?_
  · intro y hy σ
    have fixed : σ • y = y := by
      rcases Set.mem_insert_iff.mp hy with e|e
      · rw [e]; exact x.property σ
      · rw [Set.mem_singleton_iff.mp e]; exact (0 : rationalJOne N).property σ
    exact (gal σ y).symm.trans (congrArg (fun z ↦ (pts z).1) fixed)
  · intro a b ha hb ea eb
    exact (compare x.val a ha ea).trans ((congrArg (fun z ↦ (sp z).1)
      (red.trans (map_zero _).symm)).trans (compare 0 b hb eb).symm)

end OggCES.J1.GoodReduction
