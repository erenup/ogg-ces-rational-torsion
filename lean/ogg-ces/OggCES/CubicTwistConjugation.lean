import OggCES.CubicTwistPeriod
import OggCES.CubicTwistBranches

/-! # Comparing a fractional branch with integral translations in a congruence character -/

namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- Integral translation by 3u in the subgroup used in cubic descent. -/
def tripleShift (M : ℕ) (u : ℤ) : descentSubgroup M 3 :=
  ⟨T ^ (3*u), by
    constructor
    · apply Gamma0_mem.mpr
      simp [coe_T_zpow]
    · change (((T ^ (3*u) : SL(2, ℤ)).val 0 1 : ℤ) : ZMod 3) = 0
      simp [coe_T_zpow, show (3 : ZMod 3) = 0 by decide]⟩

/-- The integral conjugate representing a branch modulo the part of the period prime to r. -/
def integralBranch {M : ℕ} (g : descentSubgroup M 3) (u v t : ℤ) : descentSubgroup M 3 :=
  tripleShift M (u*t) * g * (tripleShift M (v*t))⁻¹

private abbrev reduce (n : ℕ) := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod n))

private theorem cleared_mod {n r : ℕ} (u t : ℤ) (inverse : (r : ZMod n) * (t : ZMod n) = 1) :
    (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslation r u) =
      (r : ZMod n) • (reduce n (T ^ (3 * (u*t)))).val := by
  ext i j
  change (((clearedTranslation r u) i j : ℤ) : ZMod n) =
    (r : ZMod n) * ((((T ^ (3 * (u*t)) : SL(2, ℤ)).val i j) : ℤ) : ZMod n)
  rw [coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [clearedTranslation]
  linear_combination -3 * (u : ZMod n) * inverse

theorem IsTwistBranch.reduce_eq {M n r : ℕ} {u v : ℤ} {g h : descentSubgroup M 3}
    (br : IsTwistBranch r u v g.val h.val) {t : ℤ} (inverse : (r : ZMod n) * (t : ZMod n) = 1) :
    reduce n h.val = reduce n (integralBranch g u v t).val := by
  let φ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod n) :=
    (Int.castRingHom (ZMod n)).mapMatrix
  have eqn := congrArg φ br.commutes
  rw [map_mul, map_mul] at eqn
  change (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslation r u) * (reduce n g.val).val =
    (reduce n h.val).val * (Int.castRingHom (ZMod n)).mapMatrix (clearedTranslation r v) at eqn
  rw [cleared_mod u t inverse, cleared_mod v t inverse, Matrix.smul_mul, Matrix.mul_smul] at eqn
  have e := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod n) ↦ (t : ZMod n) • A) eqn
  rw [smul_smul, smul_smul, mul_comm (t : ZMod n), inverse, one_smul, one_smul] at e
  have eqg : reduce n (T ^ (3*(u*t))) * reduce n g.val = reduce n h.val * reduce n (T ^ (3*(v*t))) :=
    Subtype.ext e
  change reduce n h.val = reduce n (T ^ (3*(u*t)) * g.val * (T ^ (3*(v*t)))⁻¹)
  rw [map_mul, map_mul, map_inv, eqg, mul_inv_cancel_right]

private theorem integral_entries {M r : ℕ} (g : descentSubgroup M 3) (u v t : ℤ)
    (lower : (g.val 1 0 : ZMod r) = 0) :
    let w := integralBranch g u v t
    (w.val 0 0 : ZMod r) = (g.val 0 0 : ZMod r) ∧
      (w.val 1 0 : ZMod r) = 0 ∧ (w.val 1 1 : ZMod r) = (g.val 1 1 : ZMod r) := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have mat : g.val.val = !![a, b; c, d] := g.val.val.eta_fin_two
  change (c : ZMod r) = 0 at lower
  let w := T ^ (3*(u*t)) * g.val * (T ^ (3*(v*t)))⁻¹
  change (w.val 0 0 : ZMod r) = (a : ZMod r) ∧
    (w.val 1 0 : ZMod r) = 0 ∧ (w.val 1 1 : ZMod r) = (d : ZMod r)
  simp [w, ← _root_.zpow_neg, coe_T_zpow, mat, lower]

private theorem unipotent_ratio {r : ℕ} {g h : SL(2, ℤ)} (gc : (g 1 0 : ZMod r) = 0)
    (hc : (h 1 0 : ZMod r) = 0) (a : (g 0 0 : ZMod r) = (h 0 0 : ZMod r))
    (d : (g 1 1 : ZMod r) = (h 1 1 : ZMod r)) : (g * h⁻¹)^r ∈ Gamma r := by
  have det := congrArg (Int.cast (R := ZMod r)) ((det_fin_two h.val).symm.trans h.property)
  have ad : (h 0 0 : ZMod r) * (h 1 1 : ZMod r) = 1 := by simpa [hc] using det
  have prod : (g * h⁻¹).val = g.val * !![h 1 1, -h 0 1; -h 1 0, h 0 0] := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    rfl
  have entry (i j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ (A i j : ZMod r)) prod
  apply unipotent_pow_mem
  · exact (entry 0 0).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, hc, a, ad])
  · exact (entry 1 0).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, gc, hc])
  · exact (entry 1 1).trans (by simp [Matrix.mul_apply, Fin.sum_univ_two, gc, d, mul_comm, ad])

/-- The value of any finite congruence cubic character on the fractional branch. -/
theorem IsTwistBranch.character_eq {M m r : ℕ} (hm : 0 < m) (prime : r.Prime)
    (away : r ≠ 3) (χ : descentSubgroup M 3 →* MuThree)
    (period : ∀ g : descentSubgroup M 3, g.val ∈ Gamma m → χ g = 1)
    {u v t : ℤ} {g h : descentSubgroup M 3} (br : IsTwistBranch r u v g.val h.val)
    (lower : (g.val 1 0 : ZMod r) = 0) (inverse : (r : ZMod (ordCompl[r] m)) * (t : ZMod (ordCompl[r] m)) = 1) :
    χ h = χ (integralBranch g u v t) := by
  let w := integralBranch g u v t
  apply cubic_eq_of_same_reduction hm prime away χ period
  · apply Gamma_mem'.mpr
    change reduce (ordCompl[r] m) (h.val * w.val⁻¹) = 1
    rw [map_mul, map_inv, br.reduce_eq inverse, mul_inv_cancel]
  · obtain ⟨a, c, d⟩ := integral_entries g u v t lower
    exact unipotent_ratio (br.lowerLeft ▸ lower) c (br.upperLeft.trans a.symm) (br.lowerRight.trans d.symm)

end OggCES.J0.CubicDescent

