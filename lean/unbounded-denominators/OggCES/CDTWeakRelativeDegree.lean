module
public import OggCES.CDTPrincipalDegreeLower
public import OggCES.CDTWeakFieldDiskDegree
public import OggCES.CDTWeakConstantDescent

/-! The actual weak and congruence fields have logarithmically bounded relative
degree as soon as the punctured disk maps and congruence boundedness are supplied. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.CDTLambdaCoordinate Set Metric
open scoped Topology

theorem M_one : M 1 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [M,ite_eq_right (by decide : (1:ℕ) ≠ 0)] at hx
  apply IntermediateField.mem_bot.mpr
  refine ⟨⟨x,?_⟩,rfl⟩
  apply rational_constant_descent (fun y hy ↦ (lambda_in_congruence 1 hy).2) hx.2
  have mem := hx.1
  simp only [Nat.mul_one] at mem
  rw [gamma_two_field_over_constants] at mem
  exact (Subfield.closure_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr
    (show lambdaGenerator.value.val ∈ base from Subfield.subset_closure (Set.mem_singleton _))))) mem

theorem weak_relative_degree (incl : ∀ n, M n ≤ R n)
    (disks : ∀ n : ℕ, 2 ≤ n → ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0 = 0 ∧
      (∀ z ∈ ball 0 1, deriv F z ≠ 0) ∧ Schwarz.scale n ≤ ‖deriv F 0‖ ∧
      ∀ z ∈ ball 0 1, F z^n ≠ 1) :
    (∀ n, FiniteDimensional base (R n)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0<n → (Module.finrank base (R n):ℝ) ≤
        B*(1+Real.log n)*(Module.finrank base (M n):ℝ) := by
  obtain ⟨C,cp,upper⟩ := weak_degree_of_disk
  have big (n : ℕ) (pos : 2≤n) : FiniteDimensional base (R n) ∧
      (Module.finrank base (R n):ℝ) ≤ C*(n:ℝ)^3*(1+Real.log (4*(n:ℝ)^3)) := by
    obtain ⟨F,hol,zero,et,scale,av⟩ := disks n pos
    exact upper n pos F hol zero et scale av
  have finite (n : ℕ) : FiniteDimensional base (R n) := by
    by_cases ge : 2≤n
    · exact (big n ge).1
    interval_cases n
    · rw [R, ite_eq_left rfl]; infer_instance
    · have _ := (big 2 (by decide)).1
      let f := IntermediateField.inclusion (R_mono (n:=1) (m:=2) (by decide) (by decide) (by decide))
      exact FiniteDimensional.of_injective f.toLinearMap f.injective
  refine ⟨finite,?_⟩
  let D : ℝ := 8 * (CongruenceSubgroup.Gamma 2).index
  have dp : 0≤D := by dsimp [D]; positivity
  let B := C*D*(4+Real.log 4)
  have log4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have bp : 0≤B := by dsimp [B]; positivity
  refine ⟨B+Module.finrank base (R 1),by positivity,?_⟩
  intro n hn
  have _ := finite n
  let f := IntermediateField.inclusion (incl n)
  have _ := FiniteDimensional.of_injective f.toLinearMap f.injective
  by_cases ge : 2≤n
  · have bound := (big n ge).2
    have cube : (n:ℝ)^3 ≤ D * Module.finrank base (M n) := by
      dsimp [D]; exact_mod_cast principal_degree_cubic hn
    have nn : 0 < (n:ℝ) := by exact_mod_cast hn
    have lp : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at bound
    have logb : 1 + (Real.log 4 + 3*Real.log n) ≤ (4+Real.log 4)*(1+Real.log n) := by
      nlinarith [mul_nonneg log4 lp]
    calc
      _ ≤ C*(n:ℝ)^3*(1+(Real.log 4+3*Real.log n)) := bound
      _ ≤ C*(D*Module.finrank base (M n))*((4+Real.log 4)*(1+Real.log n)) := by gcongr
      _ = B*(1+Real.log n)*Module.finrank base (M n) := by dsimp [B]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain rfl : n=1 := by omega
    rw [M_one]
    simp [bp]

end OggCES.CDT.WeakFields
