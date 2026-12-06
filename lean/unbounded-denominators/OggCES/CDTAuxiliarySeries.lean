module

public import Mathlib.NumberTheory.SiegelsLemma
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Finsupp.Option
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic

/-! The finite jet system of CDT §2.1. Rows are all monomials of total
degree below the vanishing order. Siegel's lemma supplies a small nonzero
integral relation among the jets of independent integral series. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset Finsupp MvPowerSeries
attribute [local instance] Matrix.seminormedAddCommGroup

/-- All coefficients through total degree n, including the constant term. -/
def jets (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (finite_of_degree_le n).toFinset

@[simp] theorem mem_jets {σ : Type*} [Finite σ] {n : ℕ} {v : σ →₀ ℕ} :
    v ∈ jets σ n ↔ v.degree ≤ n := Set.Finite.mem_toFinset _

/-- Padding the exponent by its unused degree gives the exact row count. -/
theorem card_jets (σ : Type*) [Fintype σ] (n : ℕ) :
    (jets σ n).card = (Fintype.card σ + n).choose n := by
  classical
  let A := (univ : Finset (Option σ)).finsuppAntidiag n
  have memA (v : Option σ →₀ ℕ) : v ∈ A ↔ v none + v.some.degree = n := by
    simp [A, Fintype.sum_option, degree_eq_sum]
  let e : ↥(jets σ n) ≃ ↥A := {
    toFun v := ⟨v.val.optionElim (n-v.val.degree), (memA _).mpr (by
      simpa using Nat.sub_add_cancel (mem_jets.mp v.property))⟩
    invFun u := ⟨u.val.some, mem_jets.mpr (by have := (memA _).mp u.property; omega)⟩
    left_inv v := by apply Subtype.ext; simp
    right_inv u := by
      apply Subtype.ext
      ext a
      cases a with
      | none =>
        simp only [optionElim_apply_none]
        have := (memA _).mp u.property
        omega
      | some a => simp }
  calc
    _ = A.card := by simpa using Fintype.card_congr e
    _ = _ := by simp [A, card_finsuppAntidiag_nat_eq_choose, Nat.add_right_comm]

/-- Integer matrix used in the auxiliary function construction. -/
def jetMatrix {σ I : Type*} [Finite σ] (n : ℕ) (f : I → MvPowerSeries σ ℤ) :
    Matrix (jets σ n) I ℤ := fun d i ↦ coeff d.val (f i)

/-- Finite, quantitative Siegel bound. The resulting auxiliary series
is nonzero and all coefficients of total degree at most n vanish. -/
theorem integral_auxiliary {σ I : Type*} [Fintype σ] [Fintype I] (n : ℕ)
    (f : I → MvPowerSeries σ ℤ) (indep : LinearIndependent ℤ f)
    (more : (Fintype.card σ + n).choose n < Fintype.card I) :
    ∃ c : I → ℤ, (∑ i, c i • f i) ≠ 0 ∧
      ((n+1 : ℕ) : ℕ∞) ≤ (∑ i, c i • f i).order ∧
      ‖c‖ ≤ ((Fintype.card I : ℝ) * max 1 ‖jetMatrix n f‖) ^
        (((Fintype.card σ+n).choose n : ℝ) / ((Fintype.card I : ℝ) - (Fintype.card σ+n).choose n)) := by
  classical
  have size : Fintype.card (jets σ n) = (Fintype.card σ+n).choose n := by simp [card_jets]
  have pos : 0 < Fintype.card (jets σ n) := by
    rw [size]
    exact Nat.choose_pos (by omega)
  obtain ⟨c, nc, kernel, bound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le
    (jetMatrix n f) (size ▸ more) pos
  refine ⟨c, fun hc ↦ nc (funext (Fintype.linearIndependent_iff.mp indep c hc)), ?_, ?_⟩
  · apply nat_le_order
    intro d hd
    have row := congrFun kernel (⟨d, mem_jets.mpr (by omega)⟩ : jets σ n)
    have cm (i : I) : coeff d (c i • f i) = c i * coeff d (f i) := rfl
    simpa only [map_sum, cm, Matrix.mulVec, dotProduct, jetMatrix,
      Pi.zero_apply, mul_comm] using row
  · simpa only [size] using bound

end OggCES.CDT
