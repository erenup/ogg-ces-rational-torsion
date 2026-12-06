module
public import OggCES.CDTWeakLinearDisjoint

/-! Relative-degree doubling for the genuine fields reduces to existence of
one new weak modular function outside the compositum. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence Metric
open scoped Topology
set_option maxHeartbeats 3500000

private theorem relative_product {A B : IntermediateField base PuiseuxAmbient} (h : A ≤ B) :
    Module.finrank base A * Module.finrank A (IntermediateField.extendScalars h) = Module.finrank base B :=
  Module.finrank_mul_finrank base A (IntermediateField.extendScalars h)

theorem weak_degree_double {n k : ℕ} (hn : 0<n) (hk : 0<k)
    [FiniteDimensional base (R (n*k))] {x : PuiseuxAmbient} (mem : x ∈ R (n*k))
    (new : x ∉ R n ⊔ M (n*k)) :
    2*(Module.finrank base (R n)/Module.finrank base (M n)) ≤
      Module.finrank base (R (n*k))/Module.finrank base (M (n*k)) := by
  have hnk := Nat.mul_pos hn hk
  have rn : R n ≤ R (n*k) := R_mono hn hnk (dvd_mul_right _ _)
  have mn : M n ≤ M (n*k) := M_mono hn hnk (dvd_mul_right _ _)
  have rc := (principal_le_weak n).trans rn
  let A := weakOverPrincipal n
  let B := principalOverPrincipal hn hk
  let C := IntermediateField.extendScalars rc
  have finF (K : IntermediateField base PuiseuxAmbient) (hK : K ≤ R (n*k)) :
      FiniteDimensional base K := by
    let f := IntermediateField.inclusion hK
    exact FiniteDimensional.of_injective f.toLinearMap f.injective
  have _ := finF (M n) rc
  have _ := finF (M (n*k)) (principal_le_weak _)
  have _ : FiniteDimensional base B := finF (M (n*k)) (principal_le_weak _)
  have _ : FiniteDimensional base C := inferInstanceAs (FiniteDimensional base (R (n*k)))
  have _ : FiniteDimensional (M n) B := FiniteDimensional.right base (M n) B
  have _ : FiniteDimensional (M n) C := FiniteDimensional.right base (M n) C
  have incl : A ⊔ B ≤ C := sup_le (show A ≤ C from rn) (show B ≤ C from principal_le_weak _)
  have outside : x ∉ A ⊔ B := by
    change x ∉ IntermediateField.extendScalars (principal_le_weak n) ⊔ IntermediateField.extendScalars mn
    rw [IntermediateField.extendScalars_sup]
    exact new
  have ld : A.LinearDisjoint B := weak_principal_linearDisjoint hn hk
  have low := degree_double_of_new_element A B C incl ld (show x ∈ C from mem) outside
  have fR : Module.finrank base (M n)*Module.finrank (M n) A = Module.finrank base (R n) :=
    relative_product (principal_le_weak n)
  have fB : Module.finrank base (M n)*Module.finrank (M n) B = Module.finrank base (M (n*k)) :=
    relative_product mn
  have fC : Module.finrank base (M n)*Module.finrank (M n) C = Module.finrank base (R (n*k)) :=
    relative_product rc
  have pos : 0<Module.finrank base (M n) := Module.finrank_pos
  rw [← fR,← fC,← fB,Nat.mul_div_cancel_left _ pos,Nat.mul_div_mul_left _ _ pos]
  exact (Nat.le_div_iff_mul_le (show 0<Module.finrank (M n) B from Module.finrank_pos)).mpr
    (by simpa only [Nat.mul_assoc] using low)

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
