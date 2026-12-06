import OggCES.CDTWeakLinearDisjoint

/-! Relative-degree doubling for the genuine fields reduces to existence of
one new weak modular function outside the compositum. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence Metric
open scoped Topology
set_option maxHeartbeats 3500000

attribute [local instance 2000] rModule mModule

private theorem relative_product {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (h : A ≤ B) :
    Module.finrank k A * Module.finrank A (IntermediateField.extendScalars h) = Module.finrank k B :=
  Module.finrank_mul_finrank k A (IntermediateField.extendScalars h)

theorem intermediate_finite {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (h : A ≤ B) [FiniteDimensional k B] : FiniteDimensional k A :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

/-- Relative degree after replacing the base by a subfield in a finite tower. -/
theorem finite_extend_of_le {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B C : IntermediateField k L} (h : A ≤ B) (h' : B ≤ C) [FiniteDimensional k C] :
    FiniteDimensional A (IntermediateField.extendScalars h) := by
  let _ : FiniteDimensional k (IntermediateField.extendScalars h) := intermediate_finite h'
  exact FiniteDimensional.right k A (IntermediateField.extendScalars h)

theorem finite_field_rank_pos (k L : Type*) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] : 0 < Module.finrank k L := Module.finrank_pos

/-- A new element outside the compositum of linearly disjoint intermediate fields
doubles the quotient of the two absolute degrees. -/
theorem relative_degree_double {k L : Type*} [Field k] [Field L] [Algebra k L]
    {D U H V : IntermediateField k L} [FiniteDimensional k V]
    (hU : D ≤ U) (hH : D ≤ H) (uV : U ≤ V) (hV : H ≤ V)
    (ld : (IntermediateField.extendScalars hU).LinearDisjoint (IntermediateField.extendScalars hH))
    {x : L} (hx : x ∈ V) (outside : x ∉ U ⊔ H) :
    2 * (Module.finrank k U / Module.finrank k D) ≤ Module.finrank k V / Module.finrank k H := by
  let A := IntermediateField.extendScalars hU
  let B := IntermediateField.extendScalars hH
  let C := IntermediateField.extendScalars (hU.trans uV)
  let _ : FiniteDimensional k D := intermediate_finite (hU.trans uV)
  let _ : FiniteDimensional D B := finite_extend_of_le hH hV
  let _ : FiniteDimensional D C := finite_extend_of_le (hU.trans uV) (le_refl V)
  have inc : A ⊔ B ≤ C := sup_le (show A ≤ C from uV) (show B ≤ C from hV)
  have newElem : x ∉ A ⊔ B := by
    change x ∉ IntermediateField.extendScalars hU ⊔ IntermediateField.extendScalars hH
    rw [IntermediateField.extendScalars_sup]
    exact outside
  have bound := degree_double_of_new_element A B C inc ld (show x ∈ C from hx) newElem
  have pos : 0 < Module.finrank k D := Module.finrank_pos
  rw [← relative_product hU, ← relative_product (hU.trans uV), ← relative_product hH,
    Nat.mul_div_cancel_left _ pos, Nat.mul_div_mul_left _ _ pos]
  exact (Nat.le_div_iff_mul_le (finite_field_rank_pos D B)).mpr
    (by simpa only [Nat.mul_assoc] using bound)

theorem weak_degree_double {n k : ℕ} (hn : 0<n) (hk : 0<k)
    [FiniteDimensional base (R (n*k))] {x : PuiseuxAmbient} (mem : x ∈ R (n*k))
    (new : x ∉ R n ⊔ M (n*k)) :
    2*(Module.finrank base (R n)/Module.finrank base (M n)) ≤
      Module.finrank base (R (n*k))/Module.finrank base (M (n*k)) := by
  have hnk := Nat.mul_pos hn hk
  have rn : R n ≤ R (n*k) := R_mono hn hnk (dvd_mul_right _ _)
  have mn : M n ≤ M (n*k) := M_mono hn hnk (dvd_mul_right _ _)
  have _ : FiniteDimensional (M n) (principalOverPrincipal hn hk) :=
    finite_extend_of_le mn (principal_le_weak (n*k))
  exact relative_degree_double (principal_le_weak n) mn rn (principal_le_weak _)
    (weak_principal_linearDisjoint hn hk) mem new

/-- Once the analytic disk maps and the new-element theorem of CDT 4.3.1
are available, all degree comparisons and congruence identifications are automatic. -/
theorem integerCDT_of_disks_and_new_element
    (disks : ∀ n : ℕ, 2 ≤ n → ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      (∀ z ∈ ball 0 1, deriv F z ≠ 0) ∧ Schwarz.scale n ≤ ‖deriv F 0‖ ∧
      ∀ z ∈ ball 0 1, F z^n ≠ 1)
    (new : ∀ n p : ℕ, 0<n → p.Prime → ¬p ∣ 2*n → M n ≠ R n →
      ∃ x ∈ R (n*p), x ∉ R n ⊔ M (n*p)) : IntegerCDT := by
  obtain ⟨finite,upper⟩ := weak_relative_degree principal_le_weak disks
  apply integerCDT_of_degree_growth finite principal_le_weak _ upper
  intro n p hn hp good excess
  obtain ⟨x,mem,outside⟩ := new n p hn hp good excess
  exact weak_degree_double hn hp.pos mem outside

end OggCES.CDT.WeakFields
