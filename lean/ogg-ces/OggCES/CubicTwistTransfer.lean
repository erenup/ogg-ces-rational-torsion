import OggCES.CubicTwistConjugation
import OggCES.CubicRootMultiplier

/-! # The product of cubic multipliers of the r fractional translates -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier
open scoped MatrixGroups

/-- For r² ∣ M, the product of the character values of the branches is χ(γ)^r.
The period can have arbitrary r-adic valuation. -/
theorem twist_character_product {M r : ℕ} [Fact r.Prime] (away : r ≠ 3) (level : r^2 ∣ M)
    (χ : descentSubgroup M 3 →* MuThree)
    (period : ∃ m : ℕ+, ∀ g : descentSubgroup M 3, g.val ∈ Gamma m → χ g = 1)
    (g : descentSubgroup M 3) (π : Equiv.Perm (ZMod r)) (h : ZMod r → descentSubgroup M 3)
    (branch : ∀ j, IsTwistBranch r j.val (π j).val g.val (h j).val) :
    ∏ j, χ (h j) = χ g ^ r := by
  classical
  have prime : r.Prime := Fact.out
  obtain ⟨m, hm⟩ := period
  let n := ordCompl[r] (m : ℕ)
  have cop : r.Coprime n := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl prime m.property.ne')
  let z := ZMod.unitOfCoprime r cop
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (↑z⁻¹ : ZMod n)
  have inverse : (r : ZMod n) * (t : ZMod n) = 1 := by
    rw [ht, ← ZMod.coe_unitOfCoprime r cop]
    exact z.mul_inv
  have lower : (g.val 1 0 : ZMod r) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have dv := (dvd_pow_self r (by decide : 2 ≠ 0)).trans level
    exact (show (r : ℤ) ∣ (M : ℤ) by exact_mod_cast dv).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property.1))
  let a (j : ZMod r) := χ (tripleShift M (j.val * t))
  have val (j : ZMod r) : χ (h j) = a j * χ g * (a (π j))⁻¹ := by
    rw [(branch j).character_eq m.property prime away χ hm (t := t) lower inverse]
    simp [integralBranch, a]
  simp_rw [val]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Equiv.prod_comp π a]
  simp [mul_comm]

/-- A radical in the congruence tower supplies the finite period used in the transfer. -/
theorem multiplier_twist_branches {M r : ℕ} [Fact r.Prime] (away : r ≠ 3) (level : r^2 ∣ M)
    {y : tower} (ny : y ≠ 0) {χ : descentSubgroup M 3 →* MuThree}
    (law : Multiplier _ y χ) (g : descentSubgroup M 3) :
    ∃ π : Equiv.Perm (ZMod r), ∃ h : ZMod r → descentSubgroup M 3,
      (∀ j, IsTwistBranch r j.val (π j).val g.val (h j).val) ∧ ∏ j, χ (h j) = χ g ^ r := by
  obtain ⟨π, h, branch⟩ := twist_branches Fact.out level g
  exact ⟨π, h, branch, twist_character_product away level χ (multiplier_period ny law) g π h branch⟩

end OggCES.J0.CubicDescent

