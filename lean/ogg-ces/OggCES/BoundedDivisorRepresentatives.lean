import Theorems.Thm_AlgebraicCurve_ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
import Theorems.Thm_AlgebraicCurve_ell_le_ell_sub_single_add_deg
import Theorems.Thm_AlgebraicCurve_lSpace_eq_bot_of_degree_neg
import Theorems.Thm_AlgebraicCurve_IsCurveOver_exists_separating_transcendental
import Definitions.Def_AlgebraicCurve_ConstantReduction

/-! # A unique degree-zero representative with a minimal pole at a marked point -/

noncomputable section
namespace OggCES.RationalCurveDivisors

open AlgebraicCurve
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem class_eq_iff {D E : Divisor.degZero (K := K) (F := F)} :
    Pic0.mk D = Pic0.mk E ↔ Divisor.IsPrincipal (D.val-E.val) :=
  QuotientAddGroup.eq_iff_sub_mem

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- At the first nonnegative twist which has a section, its space is a line. -/
theorem exists_one_dimensional_twist (P : Place K F) (degP : P.deg = 1)
    (D : Divisor.degZero (K := K) (F := F)) :
    ∃ m : ℕ, ell (D.val + Finsupp.single P (m:ℤ)) = 1 := by
  classical
  let A (i : ℤ) := D.val + Finsupp.single P i
  have degD : D.val.degree = 0 := D.property
  have degA (i : ℤ) : (A i).degree = i := by simp [A,degD,degP]
  have previous (i : ℤ) : A i - Finsupp.single P 1 = A (i-1) := by
    simp only [A,Finsupp.single_sub]
    abel
  obtain ⟨x,hx,fin,sep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have ex : ∃ m : ℕ, 0 < ell (A (m:ℤ)) := by
    refine ⟨2*genusFF K F,?_⟩
    have high : 2*(genusFF K F:ℤ)-1 ≤ (A ((2*genusFF K F:ℕ):ℤ)).degree := by rw [degA]; omega
    have rr := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable K x hx fin sep _ high
    rw [degA] at rr
    omega
  let m := Nat.find ex
  have pos : 0 < ell (A (m:ℤ)) := Nat.find_spec ex
  have emptyPrev : ell (A ((m:ℤ)-1)) = 0 := by
    by_cases z : m = 0
    · have neg : (A ((m:ℤ)-1)).degree < 0 := by rw [degA,z]; decide
      change Module.finrank K (LSpace _) = 0
      rw [lSpace_eq_bot_of_degree_neg neg]
      simp
    · obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero z
      have prev : ¬ 0 < ell (A (t:ℤ)) := Nat.find_min ex (show t < m by omega)
      rw [show (m:ℤ)-1=(t:ℤ) by omega]
      omega
  have dim := ell_le_ell_sub_single_add_deg (A (m:ℤ)) P
  rw [previous,emptyPrev,degP] at dim
  exact ⟨m,by change ell (A (m:ℤ)) = 1; omega⟩

/-- A marked degree-one place gives a representative characterized entirely by
its class and the effectivity of a twist. This uniqueness gives Galois descent. -/
theorem exists_unique_effective_twist (P : Place K F) (degP : P.deg = 1)
    (D : Divisor.degZero (K := K) (F := F)) :
    ∃ m : ℕ, ∃! E : Divisor.degZero (K := K) (F := F),
      Pic0.mk E = Pic0.mk D ∧ 0 ≤ E.val + Finsupp.single P (m:ℤ) := by
  classical
  obtain ⟨m,dimension⟩ := exists_one_dimensional_twist P degP D
  let A := D.val + Finsupp.single P (m:ℤ)
  have dim : Module.finrank K (LSpace A) = 1 := dimension
  let _ : Nontrivial (LSpace A) := Module.nontrivial_of_finrank_eq_succ dim
  obtain ⟨f,fn⟩ := exists_ne (0 : LSpace A)
  have fne : (f:F) ≠ 0 := fun z ↦ fn (Subtype.ext z)
  obtain ⟨df,orders,degree⟩ := HasPrincipalDivisors.exists_divisor (K := K) (f:F) fne
  let E : Divisor.degZero (K := K) (F := F) := D + ⟨df,degree⟩
  have cls : Pic0.mk E = Pic0.mk D := class_eq_iff.mpr ⟨f,fne,fun v ↦ by
    change D.val v + df v - D.val v = _
    rw [orders v]
    abel⟩
  have eff : 0 ≤ E.val + Finsupp.single P (m:ℤ) := by
    intro v
    have bound := ((mem_lSpace_iff_ord.mp f.property).resolve_left fne) v
    change -(D.val v + Finsupp.single P (m:ℤ) v) ≤ v.ord (f:F) at bound
    change 0 ≤ D.val v + df v + Finsupp.single P (m:ℤ) v
    rw [orders v]
    omega
  refine ⟨m,E,⟨cls,eff⟩,?_⟩
  rintro E' ⟨eqn,nonneg⟩
  obtain ⟨h,hn,oh⟩ := class_eq_iff.mp eqn
  have hmem : h ∈ LSpace A := mem_lSpace_iff_ord.mpr (.inr fun v ↦ by
    have b := nonneg v
    have o := oh v
    change 0 ≤ E'.val v + Finsupp.single P (m:ℤ) v at b
    change E'.val v - D.val v = v.ord h at o
    change -(D.val v + Finsupp.single P (m:ℤ) v) ≤ v.ord h
    omega)
  obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_nonzero' _ fn).mp dim ⟨h,hmem⟩
  have scale : algebraMap K F b * (f:F) = h := by
    simpa only [Submodule.coe_smul,Algebra.smul_def] using congrArg Subtype.val hb
  have bn : b ≠ 0 := by
    rintro rfl
    apply hn
    simpa using scale.symm
  apply Subtype.ext
  ext v
  have o := oh v
  change E'.val v - D.val v = v.ord h at o
  rw [← scale,v.ord_mul ((map_ne_zero _).mpr bn) fne,ConstantReduction.ord_algebraMap v bn,zero_add] at o
  change E'.val v = D.val v + df v
  rw [orders v]
  omega

end OggCES.RationalCurveDivisors

