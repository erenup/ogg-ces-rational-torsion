import OggCES.CDTIntegerTheorem
import OggCES.RationalBoundaryManinDrinfeld

/-! The large-prime theorem on the normalized compact curve, from the
good Hecke action on its rational primary classes. -/

section
noncomputable section
namespace OggCES.J0.RationalLevel
open AlgebraicGeometry NormalizedCharts CompactWeil CompactChart CompactHecke FourierDivisor

/-- Scalar action on the rational ℓ-power torsion at every good prime. -/
def PrimaryHeckeAction (ℓ : ℕ) : Prop :=
  ∀ {N q : ℕ} (hn : 0<N) (hq : q.Prime), ¬q∣N →
    ∀ (x : classGroup ℚ N hn.ne') (k : ℕ), ℓ^k • x=0 → classOp hn hq.ne_zero x=(q+1) • x

theorem all_levels_of_primary_hecke {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hecke : PrimaryHeckeAction ℓ)
    (N : ℕ) (hn : 0<N) : OggCES.UnitFactorization (openDivisor hn.ne') ℓ :=
  all_levels_of_criteria (.ofIntegerCDT ℓ OggCES.CDT.WeakFields.integerCDT)
    (divisibility_of_primary_hecke (fun hL hq good d k kill ↦ hecke hL hq good (toClass hL d) k kill)) large N hn

theorem three_primary_of_primary_hecke {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) (hecke : PrimaryHeckeAction ℓ)
    (N : ℕ) (hn : 0<N) :
    let J := degreeZeroClasses ℚ N hn.ne'
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricBoundaryClasses N hn.ne' ⊓ P ∧
      geometricBoundaryClasses N hn.ne' ⊓ P = boundaryClasses N hn.ne' ℚ ⊓ P :=
  three_primary_of_fourier_factorization N hn.ne' Fact.out (all_levels_of_primary_hecke large hecke N hn)

/-- On this curve, rational cuspidality at all levels is also sufficient
for the scalar good-prime action. -/
theorem primary_hecke_iff_cuspidal {ℓ : ℕ} [Fact ℓ.Prime] (large : 5≤ℓ) :
    PrimaryHeckeAction ℓ ↔ ∀ {N : ℕ} (hn : 0<N),
      AddCommGroup.primaryComponent (degreeZeroClasses ℚ N hn.ne') ℓ ≤ boundaryClasses N hn.ne' ℚ := by
  constructor
  · intro hecke N hn a ha
    obtain ⟨k,hk⟩ := ha
    have tors : a∈AddCommGroup.torsion _ := (AddCommGroup.mem_torsion a).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ^k,pow_pos (Fact.out : ℓ.Prime).pos _,hk⟩)
    obtain ⟨e₁,e₂⟩ := three_primary_of_primary_hecke large hecke N hn
    have mem : a∈AddCommGroup.torsion _ ⊓ AddCommGroup.primaryComponent _ ℓ := ⟨tors,k,hk⟩
    rw [e₁,e₂] at mem
    exact mem.1
  · intro boundary N q hn hq good x k kill
    let a := primaryClass hn (Fact.out : ℓ.Prime).ne_zero x kill
    have ha : a∈AddCommGroup.primaryComponent _ ℓ := ⟨k,Subtype.ext kill⟩
    obtain ⟨b,db,ob,eb⟩ := (mem_boundaryClasses_iff N hn.ne' ℚ a).mp (boundary hn ha)
    change classOp hn hq.ne_zero a.val=(q+1) • a.val
    rw [← eb,classOp_mk,rational_boundary_hecke hn hq good b db ob,map_nsmul]

end OggCES.J0.RationalLevel
