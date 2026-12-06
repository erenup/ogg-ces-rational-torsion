import OggCES.CubicFractionalShift
import OggCES.CubicTwistBranches

/-! # The fractional branch identity in the congruence function field -/

namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups

private theorem integral_commutation {r : ℕ} (hr : 0 < r) {u v : ℤ} {g h G H : SL(2, ℤ)}
    (br : IsTwistBranch r u v g h) (rg : DilationRel r g G) (rh : DilationRel r h H) :
    T^(3*u) * G = H * T^(3*v) := by
  have en (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A i j) br.commutes
  have e00 := en 0 0
  have e01 := en 0 1
  have e11 := en 1 1
  simp [clearedTranslation, Matrix.mul_apply, Fin.sum_univ_two, rg.2.2.1, rh.2.2.1] at e00 e01 e11
  have nr : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Subtype.ext
  change (T ^ (3*u) : SL(2, ℤ)).val * G.val = H.val * (T ^ (3*v) : SL(2, ℤ)).val
  rw [coe_T_zpow, coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, rg.1, rg.2.1, rg.2.2.2, rh.1, rh.2.1, rh.2.2.2]
  · apply mul_left_cancel₀ nr
    linear_combination e00
  · linear_combination e01
  · exact mul_left_cancel₀ nr (rg.2.2.1.symm.trans (br.lowerLeft.symm.trans rh.2.2.1))
  · apply mul_left_cancel₀ nr
    linear_combination e11

/-- Pulling a translated function back by γ is the translated pullback by its
integral branch representative. -/
theorem IsTwistBranch.slash_shift {r : ℕ} (hr : 0 < r) {u v : ℤ} {g h : SL(2, ℤ)}
    (br : IsTwistBranch r u v g h) (cg : g ∈ Gamma0 r) (x : tower) :
    modularSlash g (fractionalShift hr (3*u) x) = fractionalShift hr (3*v) (modularSlash h x) := by
  have ch : h ∈ Gamma0 r := Gamma0_mem.mpr (br.lowerLeft ▸ Gamma0_mem.mp cg)
  have member {a : SL(2, ℤ)} (mem : a ∈ Gamma0 r) : a ∈ Gamma0 (r*1) := by simpa using mem
  obtain ⟨G, ⟨_, rg⟩, _⟩ := dilation_existsUnique (M := 1) hr g (member cg)
  obtain ⟨H, ⟨_, rh⟩, _⟩ := dilation_existsUnique (M := 1) hr h (member ch)
  apply (towerDivide hr).injective
  rw [divide_slash hr rg, divide_fractionalShift, divide_fractionalShift, divide_slash hr rh,
    ← modularSlash_mul, ← modularSlash_mul, integral_commutation hr br rg rh]

end OggCES.J0.CubicDescent

