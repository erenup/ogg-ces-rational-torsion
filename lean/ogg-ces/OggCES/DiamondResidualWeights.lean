import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Power characters of the diamond group in residue characteristic p -/

noncomputable section
namespace OggCES.J1.Diamond

open Finset
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (ρ : (ZMod p)ˣ →* Module.End (ZMod p) V)

/-- The unnormalized projection onto the power character d ↦ dⁱ. -/
def weightSum (i : ℕ) (x : V) : V := ∑ d : (ZMod p)ˣ, (d : ZMod p)^i • ρ d⁻¹ x

theorem weightSum_eigen (a : (ZMod p)ˣ) (i : ℕ) (x : V) :
    ρ a (weightSum ρ i x) = (a : ZMod p)^i • weightSum ρ i x := by
  let f := fun d : (ZMod p)ˣ ↦ (d : ZMod p)^i • ρ (a*d⁻¹) x
  calc
    ρ a (weightSum ρ i x) = ∑ d : (ZMod p)ˣ, f d := by
      simp only [weightSum,f,map_sum,map_smul,← Module.End.mul_apply,← map_mul]
    _ = ∑ d : (ZMod p)ˣ, f (d*a) := (Equiv.sum_comp (Equiv.mulRight a) f).symm
    _ = (a : ZMod p)^i • weightSum ρ i x := by
      simp only [f,weightSum,Units.val_mul,mul_pow,mul_inv_rev,mul_inv_cancel_left,Finset.smul_sum,smul_smul]
      exact sum_congr rfl fun d _ ↦ by rw [mul_comm ((d : ZMod p)^i) ((a : ZMod p)^i)]

/-- Summing the p−1 projections gives multiplication by p−1, invertible in 𝔽ₚ. -/
theorem sum_weightSum (x : V) :
    ∑ i ∈ range (p-1), weightSum ρ i x = ((p-1 : ℕ) : ZMod p) • x := by
  classical
  simp only [weightSum]
  rw [sum_comm]
  calc
    _ = ∑ d : (ZMod p)ˣ, (∑ i ∈ range (p-1), (d : ZMod p)^i) • ρ d⁻¹ x :=
      sum_congr rfl fun _ _ ↦ (sum_smul ..).symm
    _ = _ := by
      rw [sum_eq_single (1 : (ZMod p)ˣ)]
      · simp
      · intro d _ hd
        have ne : (d : ZMod p) ≠ 1 := fun h ↦ hd (Units.ext h)
        rw [geom_sum_eq ne,ZMod.pow_card_sub_one_eq_one (Units.ne_zero d),sub_self,zero_div,zero_smul]
      · simp

/-- In a representation where −1 acts trivially and the total diamond trace
vanishes, any nonzero vector gives a nonzero eigenvector of positive even
weight less than p−1. No finite dimensionality assumption is needed. -/
theorem exists_even_weight (large : 5 ≤ p) (sign : ρ (-1) = 1)
    (trace : ∀ v : V, ∑ d : (ZMod p)ˣ, ρ d v = 0) {x : V} (nonzero : x ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i < p-1 ∧ Even i ∧
      ∃ y : V, y ≠ 0 ∧ ∀ d : (ZMod p)ˣ, ρ d y = (d : ZMod p)^i • y := by
  classical
  have someWeight : ∃ i ∈ range (p-1), weightSum ρ i x ≠ 0 := by
    by_contra! zero
    have h := sum_weightSum ρ x
    rw [sum_eq_zero zero] at h
    have non : ((p-1 : ℕ) : ZMod p) ≠ 0 := fun e ↦
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    exact nonzero ((smul_eq_zero.mp h.symm).resolve_left non)
  obtain ⟨i,hi,non⟩ := someWeight
  have pos : 0 < i := Nat.pos_of_ne_zero fun h ↦ non (by
    subst i
    calc
      weightSum ρ 0 x = ∑ d : (ZMod p)ˣ, ρ d⁻¹ x := by simp [weightSum]
      _ = ∑ d : (ZMod p)ˣ, ρ d x := Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun d : (ZMod p)ˣ ↦ ρ d x)
      _ = 0 := trace x)
  have even : Even i := by
    let : Fact (2 < p) := ⟨by omega⟩
    have h := weightSum_eigen ρ (-1) i x
    have scalar : (-1 : ZMod p)^i = 1 := by
      apply smul_left_injective (ZMod p) non
      simpa only [sign,Module.End.one_apply,Units.val_neg,Units.val_one,one_smul] using h.symm
    exact (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp scalar
  exact ⟨i,pos,mem_range.mp hi,even,weightSum ρ i x,non,fun d ↦ weightSum_eigen ρ d i x⟩

end OggCES.J1.Diamond
