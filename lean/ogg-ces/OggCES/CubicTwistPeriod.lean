import OggCES.PrimePowerCongruenceLift
import OggCES.CubicDescentSubgroup

/-! # The unipotent part of a congruence cubic character away from three -/

namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

/-- A matrix that reduces to an upper unipotent modulo r has r-th power in Γ(r). -/
theorem unipotent_pow_mem {r : ℕ} {g : SL(2, ℤ)} (a : (g 0 0 : ZMod r) = 1)
    (c : (g 1 0 : ZMod r) = 0) (d : (g 1 1 : ZMod r) = 1) : g ^ r ∈ Gamma r := by
  let red := SpecialLinearGroup.map (Int.castRingHom (ZMod r)) (n := Fin 2)
  let u := g 0 1
  have same : red g = red (T ^ u) := by
    ext i j
    change (g i j : ZMod r) = (((T ^ u : SL(2, ℤ)).val i j : ℤ) : ZMod r)
    rw [ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [a, c, d, u]
  apply Gamma_mem'.mpr
  change red (g ^ r) = 1
  rw [map_pow, same, ← map_pow, ← zpow_natCast, ← _root_.zpow_mul]
  exact Gamma_mem'.mp (by
    simpa using ModularGroup_T_pow_mem_Gamma (r : ℤ) (u * (r : ℤ)) (dvd_mul_left _ _))

/-- A congruence cubic character of any subgroup kills an element which is trivial
away from r in its period and upper unipotent modulo r. -/
theorem cubic_eq_one_of_unipotent {H : Subgroup SL(2, ℤ)} {m r : ℕ} (hm : 0 < m)
    (prime : r.Prime) (away : r ≠ 3) (χ : H →* MuThree)
    (period : ∀ g : H, g.val ∈ Gamma m → χ g = 1) (g : H)
    (off : g.val ∈ Gamma (ordCompl[r] m)) (unip : g.val ^ r ∈ Gamma r) : χ g = 1 := by
  let e := m.factorization r
  have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl prime hm.ne')
  have hr : (g ^ (r ^ e)).val ∈ Gamma (r ^ e) := pow_mem_principal_pow unip e
  have hn := (Gamma (ordCompl[r] m)).pow_mem off (r ^ e)
  have both := mem_principal_mul (cop.pow_left e) hr hn
  have split : r ^ e * ordCompl[r] m = m := Nat.ordProj_mul_ordCompl_eq_self m r
  rw [split] at both
  have kill := period (g ^ (r ^ e)) both
  rw [map_pow] at kill
  have c3 : r.Coprime 3 := (Nat.coprime_primes prime (by decide : Nat.Prime 3)).mpr away
  have divides := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill)
    (orderOf_dvd_of_pow_eq_one (muThree_pow (χ g)))
  rw [(c3.pow_left e).gcd_eq_one] at divides
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp divides)

/-- The two elements have the same cubic character if their quotient is upper unipotent
modulo r and they agree on the part of the period prime to r. -/
theorem cubic_eq_of_same_reduction {H : Subgroup SL(2, ℤ)} {m r : ℕ} (hm : 0 < m)
    (prime : r.Prime) (away : r ≠ 3) (χ : H →* MuThree)
    (period : ∀ g : H, g.val ∈ Gamma m → χ g = 1) (g h : H)
    (off : (g * h⁻¹).val ∈ Gamma (ordCompl[r] m))
    (unip : (g * h⁻¹).val ^ r ∈ Gamma r) : χ g = χ h := by
  have one := cubic_eq_one_of_unipotent hm prime away χ period (g * h⁻¹) off unip
  rwa [map_mul, map_inv, mul_inv_eq_one] at one

end OggCES.J0.CubicDescent

