import OggCES.CDTGlobalDisk
import OggCES.CDTNewElementOfIhara
import OggCES.CDTPrincipalBoundedField

/-! Absolute and relative degree bounds for the fields of bounded-denominator weak modular functions. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields

attribute [local instance 2000] rModule mModule

theorem weak_degree_bound :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → FiniteDimensional base (R n) ∧
      (Module.finrank base (R n):ℝ) ≤ C*(n:ℝ)^3*(1+Real.log (4*(n:ℝ)^3)) := by
  obtain ⟨C,pos,upper⟩ := weak_degree_of_disk
  refine ⟨C,pos,fun n hn ↦ ?_⟩
  obtain ⟨F,an,f0,et,sl,av⟩ := Schwarz.global_disk n hn
  exact upper n hn F an f0 et sl av

theorem weak_relative_degree_bound :
    (∀ n, FiniteDimensional base (R n)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0<n → (Module.finrank base (R n):ℝ) ≤
        B*(1+Real.log n)*(Module.finrank base (M n):ℝ) :=
  weak_relative_degree principal_le_weak Schwarz.global_disk

theorem integerCDT_of_ihara
    (ihara : ∀ n p : ℕ, 0<n → p.Prime → ¬p ∣ 2*n → EdgeIndependence (2*n) p) :
    J0.TraceCongruence.IntegerCDT := integerCDT_of_disks_and_ihara Schwarz.global_disk ihara

end OggCES.CDT.WeakFields
