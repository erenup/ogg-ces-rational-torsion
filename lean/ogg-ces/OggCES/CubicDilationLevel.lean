import OggCES.CubicParabolicMultipliers
import Mathlib.Data.Nat.Factorization.Basic

/-! # The two independent parabolic characters at higher 3-power level -/

noncomputable section
namespace OggCES.J0.CubicCharacter

theorem parabolic_basis_deep {s m : ℕ} (ds : 3 ∣ s) (cop : ¬3 ∣ m) (U V : MuThree) :
    ∃ i k : ZMod 3, U = thetaB (translation 3)^i.val*(thetaB (translation 3)^s)^k.val ∧
      V = (thetaB (lowerGenerator 3)^(s*m))^i.val*(thetaB (lowerGenerator 3)^m)^k.val := by
  have ns : (s : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ds
  have nm : (m : ZMod 3) ≠ 0 := fun h ↦ cop ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let i := -exponent U
  let k := -(exponent V)/(m:ZMod 3)
  have coef : k*(m:ZMod 3) = -exponent V := div_mul_cancel₀ _ nm
  refine ⟨i,k,exponent_injective ?_,exponent_injective ?_⟩
  · simp [exponent_product,exponent_nat_power,ns,i]
  · simp only [exponent_product,exponent_nat_power,ZMod.natCast_zmod_val,thetaB_lower_exponent,
      Nat.cast_mul,ns,zero_mul,mul_zero,zero_add]
    linear_combination coef

/-- The coordinate change in the second eta quotient is 3^(v₃(N)−1). -/
def cubicDilation (N : ℕ) := 3^(N.factorization 3 - 1)

theorem cubicDilation_pos (N : ℕ) : 0 < cubicDilation N := pow_pos (by decide) _

theorem level_decomposition {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) :
    ∃ m : ℕ, 3 ∣ cubicDilation N ∧ ¬3 ∣ m ∧ N = cubicDilation N*(3*m) := by
  have depth : 2 ≤ N.factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization pos.ne').mp (show 3^2 ∣ N from nine)
  refine ⟨ordCompl[3] N,?_,Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) pos.ne',?_⟩
  · exact dvd_pow_self 3 (by omega : N.factorization 3 - 1 ≠ 0)
  · have e : N.factorization 3 = (N.factorization 3 - 1) + 1 := by omega
    have mul : 3^(N.factorization 3) = cubicDilation N * 3 := by
      conv_lhs => rw [e,pow_succ]
      rfl
    have fac := (Nat.ordProj_mul_ordCompl_eq_self N 3).symm
    change N = 3^N.factorization 3 * ordCompl[3] N at fac
    calc N = 3^N.factorization 3 * ordCompl[3] N := fac
         _ = cubicDilation N * (3 * ordCompl[3] N) := by rw [mul,Nat.mul_assoc]

theorem cubicDilation_level {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) : cubicDilation N*3 ∣ N := by
  obtain ⟨m,_,_,hm⟩ := level_decomposition pos nine
  exact ⟨m,hm.trans (Nat.mul_assoc _ _ _).symm⟩

end OggCES.J0.CubicCharacter
