module

public import OggCES.AlgebraicCuspCoefficients
public import Mathlib.FieldTheory.Galois.Infinite

/-! A formal algebraic branch in an algebraically closed field of
characteristic zero has all its coefficients in a single finite extension.
Finite separation of the roots and the infinite Galois correspondence
turn coefficientwise algebraicity into a uniform coefficient field. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.AlgebraicBranch
open Polynomial
open scoped Polynomial PowerSeries

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem separating_coefficients (u : PowerSeries L) (roots : Finset (PowerSeries L)) :
    ∃ s : Finset ℕ, ∀ v ∈ roots, (∀ i ∈ s, v.coeff i = u.coeff i) → v = u := by
  classical
  induction roots using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert v S _ ih =>
    obtain ⟨s,sep⟩ := ih
    by_cases same : v = u
    · exact ⟨s,fun z hz eqn ↦ (Finset.mem_insert.mp hz).elim (fun e ↦ e.trans same) (fun h ↦ sep z h eqn)⟩
    · obtain ⟨i,hi⟩ : ∃ i, v.coeff i ≠ u.coeff i := by
        by_contra! all
        exact same (PowerSeries.ext all)
      refine ⟨insert i s,fun z hz eqn ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | rest
      · exact (hi (eqn i (Finset.mem_insert_self _ _))).elim
      · exact sep z rest fun j hj ↦ eqn j (Finset.mem_insert_of_mem hj)

theorem common_field_galois [IsGalois K L] {u : PowerSeries L} (h : HasEquation K u) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ n, u.coeff n ∈ E := by
  classical
  obtain ⟨P,np,ev⟩ := h
  let m := PowerSeries.map (algebraMap K L)
  let Q := P.map m
  have nq : Q ≠ 0 := fun e ↦ np ((Polynomial.map_injective _ (PowerSeries.map_injective _ (algebraMap K L).injective))
    (e.trans (Polynomial.map_zero _).symm))
  let roots := (Polynomial.finite_setOfPred_isRoot nq).toFinset
  obtain ⟨s,sep⟩ := separating_coefficients u roots
  let A := s.image fun i ↦ u.coeff i
  let E := IntermediateField.adjoin K (A : Set L)
  refine ⟨E,IntermediateField.finiteDimensional_adjoin (fun a _ ↦ Algebra.IsIntegral.isIntegral a),fun n ↦ ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.mem_fixedField_iff]
  intro σ fix
  let action := PowerSeries.map σ.toRingHom
  have comm : action.comp m = m := by
    apply RingHom.ext
    intro y
    apply PowerSeries.ext
    intro i
    simp only [RingHom.comp_apply,action,m,PowerSeries.coeff_map]
    exact σ.commutes _
  have zero := congrArg (fun v : PowerSeries L ↦ action v) ev
  change action (P.eval₂ m u) = action 0 at zero
  rw [Polynomial.hom_eval₂,comm,map_zero] at zero
  have root : Q.IsRoot (action u) := by simpa only [Q,Polynomial.IsRoot,Polynomial.eval_map] using zero
  have eqn : action u = u := sep _ ((Polynomial.finite_setOfPred_isRoot nq).mem_toFinset.mpr root) (fun i hi ↦ by
    change σ (u.coeff i) = u.coeff i
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp fix _ (IntermediateField.subset_adjoin K _ (Finset.mem_image_of_mem _ hi)))
  exact congrArg (PowerSeries.coeff n) eqn

/-- In particular this applies to any algebraic complex Taylor branch
over a number field, even when its equation has multiple roots at q=0. -/
theorem common_field [CharZero K] [IsAlgClosed L] {u : PowerSeries L} (h : HasEquation K u) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ n, u.coeff n ∈ E := by
  let A := algebraicClosure K L
  let v : PowerSeries A := PowerSeries.mk fun n ↦ ⟨u.coeff n,mem_algebraicClosure_iff.mpr (coefficients h n)⟩
  have vu : PowerSeries.map (algebraMap A L) v = u := by ext n; simp [v]
  obtain ⟨P,hP,zero⟩ := h
  have eqn : HasEquation K v := by
    refine ⟨P,hP,PowerSeries.map_injective _ (algebraMap A L).injective ?_⟩
    rw [map_zero,Polynomial.hom_eval₂,vu,← PowerSeries.map_comp,← IsScalarTower.algebraMap_eq K A L]
    exact zero
  obtain ⟨B,fin,all⟩ := common_field_galois eqn
  refine ⟨B.map A.val,?_,fun n ↦ ⟨v.coeff n,all n,by simp [v]⟩⟩
  exact (IntermediateField.equivMap B A.val).toLinearEquiv.finiteDimensional

end OggCES.CDT.AlgebraicBranch
