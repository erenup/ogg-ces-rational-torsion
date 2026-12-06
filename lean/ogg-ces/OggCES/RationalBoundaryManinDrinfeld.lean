import OggCES.RationalCuspBoundaryPoints

/-! Rational degree-zero cusp divisors on the compact normalization are torsion
at every level. The good Hecke correspondence acts on these divisors by r+1. -/

section
noncomputable section
namespace OggCES.J0.CompactHecke
open CompactWeil CompactChart NormalizedCharts
variable {N : ℕ} (hn : 0<N)

theorem rational_boundary_torsion (b : Weil (model ℚ N hn.ne'))
    (degreeB : deg hn b=0) (openB : toOpen hn b=0) : IsOfFinAddOrder (toClass hn b) :=
  boundary_torsion_of_card_le hn (ComplexCusp.rationalBoundary_card_le hn) b degreeB openB

theorem rational_boundary_classes_torsion :
    boundaryClasses N hn.ne' ℚ ≤ AddCommGroup.torsion (degreeZeroClasses ℚ N hn.ne') := by
  intro c hc
  obtain ⟨b,zero,openB,eqn⟩ := (mem_boundaryClasses_iff N hn.ne' ℚ c).mp hc
  obtain ⟨n,pos,kill⟩ := (rational_boundary_torsion hn b zero openB).exists_nsmul_eq_zero
  apply (AddCommGroup.mem_torsion c).mpr
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n,pos,Subtype.ext ?_⟩
  change n • c.val=0
  rw [← eqn]
  exact kill

theorem rational_boundary_hecke {r : ℕ} (hr : r.Prime) (good : ¬r∣N)
    (b : Weil (model ℚ N hn.ne')) (degreeB : deg hn b=0) (openB : toOpen hn b=0) :
    onDivisors hn.ne' hr.ne_zero b=(r+1) • b :=
  boundary_eigenvalue_of_torsion hn hr good b openB (rational_boundary_torsion hn b degreeB openB)

theorem divisibility_of_primary_hecke {ℓ : ℕ} [Fact ℓ.Prime]
    (primary : ∀ {L q} (hL : 0<L) (hq : q.Prime), ¬q∣L → ∀ (d : Weil (model ℚ L hL.ne')) (k : ℕ),
      ℓ^k • toClass hL d=0 → classOp hL hq.ne_zero (toClass hL d)=(q+1) • toClass hL d) :
    RationalLevel.GoodHeckeDivisibility ℓ :=
  goodHeckeDivisibility_of_boundary_count (fun hL ↦ ComplexCusp.rationalBoundary_card_le hL) primary

end OggCES.J0.CompactHecke
