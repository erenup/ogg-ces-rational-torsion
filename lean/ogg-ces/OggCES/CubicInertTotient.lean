import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Cubic Dirichlet characters away from three at inert-prime levels -/

namespace OggCES.J0.CubicDescent

/-- If every prime factor of K is 2 modulo 3, neither K nor its Euler totient is
divisible by 3. This includes K = 1. -/
theorem inert_totient {K : ℕ} (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2) :
    Nat.Coprime 3 K ∧ K.totient.Coprime 3 := by
  have three : Nat.Prime 3 := by decide
  have no_three (m : ℕ) (h : ∀ q : ℕ, q.Prime → q ∣ m → (q:ZMod 3) = 2) : Nat.Coprime 3 m := by
    apply three.coprime_iff_not_dvd.mpr
    intro d
    exact (by decide : ((3:ℕ):ZMod 3) ≠ 2) (h 3 three d)
  refine ⟨no_three K inert,?_⟩
  induction K using Nat.recOnPrimeCoprime with
  | zero => exact False.elim ((by decide : ((3:ℕ):ZMod 3) ≠ 2) (inert 3 three (dvd_zero 3)))
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      have pd : p ∣ p^(k+1) := by rw [pow_succ]; exact dvd_mul_left p _
      have pr := inert p hp pd
      have pc : Nat.Coprime 3 p := no_three p (fun q hq d ↦ inert q hq (d.trans pd))
      have pred : Nat.Coprime 3 (p-1) := by
        apply three.coprime_iff_not_dvd.mpr
        intro d
        have z := (ZMod.natCast_eq_zero_iff (p-1) 3).mpr d
        rw [Nat.cast_sub hp.one_le, Nat.cast_one,pr] at z
        exact (by decide : (2:ZMod 3)-1 ≠ 0) z
      rw [Nat.totient_prime_pow_succ hp]
      exact ((pc.pow_right k).mul_right pred).symm
  | coprime a b _ _ hab ia ib =>
    rw [Nat.totient_mul hab]
    exact ((ia (fun p hp d ↦ inert p hp (d.trans (dvd_mul_right a b)))).symm.mul_right
      (ib (fun p hp d ↦ inert p hp (d.trans (dvd_mul_left b a)))).symm).symm

end OggCES.J0.CubicDescent
