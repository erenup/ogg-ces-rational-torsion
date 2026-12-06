module

public import OggCES.FiniteBranchField
public import OggCES.LaurentEquationDescent
public import Mathlib.RingTheory.Localization.Integral

/-! Clearing the parameter pole and the coefficient denominators gives a
single field of definition for an algebraic Laurent expansion. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.AlgebraicBranch
open Polynomial HahnSeries OggCES.J0
open scoped Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem change_series (u : PowerSeries K) :
    LaurentEquation.change (algebraMap K L) (u : LaurentSeries K) =
      ((PowerSeries.map (algebraMap K L) u : PowerSeries L) : LaurentSeries L) := by
  ext i
  simp only [LaurentEquation.change_coeff,PowerSeries.coeff_coe]
  split_ifs <;> simp

theorem common_laurent_field [CharZero K] [IsAlgClosed L] {u : LaurentSeries L}
    (P : (LaurentSeries K)[X]) (hP : P ≠ 0) (root : P.eval₂ (LaurentEquation.change (algebraMap K L)) u = 0) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ n, u.coeff n ∈ E := by
  let m := LaurentEquation.change (algebraMap K L)
  let A := LaurentSeries K
  let B := LaurentSeries L
  let _ : Algebra A B := m.toAlgebra
  let T := algebraicClosure A B
  have hu : u ∈ T := mem_algebraicClosure_iff.mpr ⟨P,hP,root⟩
  let b : LaurentSeries K := single (-u.order) 1
  have base : m b ∈ T := T.algebraMap_mem b
  have shift : m b = single (-u.order) 1 := by
    change (single (-u.order) (1:K)).map (algebraMap K L) = _
    ext i
    by_cases same : i = -u.order <;> simp [same]
  have regular : (ofPowerSeries ℤ L u.powerSeriesPart) ∈ T := by
    rw [LaurentSeries.ofPowerSeries_powerSeriesPart,← shift]
    exact T.mul_mem base hu
  obtain ⟨Q,nQ,eqn⟩ := mem_algebraicClosure_iff.mp regular
  change Q.eval₂ m (ofPowerSeries ℤ L u.powerSeriesPart) = 0 at eqn
  let F := IsLocalization.integerNormalization (nonZeroDivisors (PowerSeries K)) Q
  have nf : F ≠ 0 := fun e ↦ nQ (IsFractionRing.integerNormalization_eq_zero_iff.mp e)
  have integer := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries K)) m Q eqn
  have comm : m.comp (algebraMap (PowerSeries K) (LaurentSeries K)) =
      (ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap K L)) := by
    apply RingHom.ext
    exact change_series
  rw [comm,← Polynomial.hom_eval₂] at integer
  have eqReg : HasEquation K u.powerSeriesPart := ⟨F,nf,HahnSeries.ofPowerSeries_injective (integer.trans (map_zero _).symm)⟩
  obtain ⟨E,dim,all⟩ := common_field eqReg
  refine ⟨E,dim,fun n ↦ ?_⟩
  by_cases le : u.order ≤ n
  · have e : u.order + ((n-u.order).toNat:ℤ) = n := by omega
    simpa only [LaurentSeries.powerSeriesPart_coeff,e] using all (n-u.order).toNat
  · have z : u.coeff n = 0 := by
      by_contra ne
      exact le (HahnSeries.order_le_of_coeff_ne_zero ne)
    rw [z]
    exact E.zero_mem

end OggCES.CDT.AlgebraicBranch
