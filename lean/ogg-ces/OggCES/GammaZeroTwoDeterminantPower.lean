import OggCES.LevelTwoEtaReciprocity
import OggCES.RationalCuspOrderOrbit

/-! # Finite determinant powers on the characters of Γ₀(2) -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup CongruenceFourier CubicCharacter

local instance (n : ℕ+) : NeZero (n : ℕ) := ⟨n.property.ne'⟩

theorem levelTwo_character_eighth {f : ℕ} (χ : Gamma0 2 →* ℂˣ) (per : CongruenceAt (2^f) χ)
    (g : Gamma0 2) : (χ g)^8 = 1 := by
  obtain ⟨⟨i,j⟩, rfl, _⟩ := levelTwo_eta_basis χ per
  change ((levelTwoEtaCharacter g)^i.val * (etaSixCharacter g.val)^j.val)^8 = 1
  rw [mul_pow, pow_right_comm (levelTwoEtaCharacter g) i.val 8, levelTwo_eta_eighth, one_pow, one_mul,
    pow_right_comm (etaSixCharacter g.val) j.val 8,
    show (etaSixCharacter g.val)^8 = 1 by rw [show 8=4*2 by decide, pow_mul, etaSixCharacter_four, one_pow], one_pow]

/-- Equation (GC) for each finite determinant residue, written as the actual power
of the character. The determinant can be any unit modulo a multiple of sixteen. -/
theorem levelTwo_finite_determinant_power {f : ℕ} (χ : Gamma0 2 →* ℂˣ) (per : CongruenceAt (2^f) χ)
    {n : ℕ+} (hn : 16 ∣ (n : ℕ)) (d : (ZMod n)ˣ) {g h : Gamma0 2}
    (rel : determinantConjugate d g.val h.val) : χ h = (χ g)^d.val.val := by
  obtain ⟨σ, rfl⟩ := RationalUnit.determinant_surjective n d
  have root : (χ g)^(n:ℕ) = 1 := by
    obtain ⟨k,hk⟩ := (by decide : 8 ∣ 16).trans hn
    rw [hk, pow_mul, levelTwo_character_eighth χ per g, one_pow]
  let prim := RationalTranslation.phase_primitive (r := (n : ℕ)) n.property
  have rule := modularCyclotomicCharacter.spec ℂ prim.card_rootsOfUnity (complexLift σ).toRingEquiv
    ((mem_rootsOfUnity' (n : ℕ) (χ g)).mpr (congrArg Units.val root))
  apply Units.ext
  change (χ h : ℂ) = (χ g : ℂ)^(levelDeterminant n σ).val.val
  rw [← levelTwo_character_determinant χ per hn σ rel, levelDeterminant_complex]
  exact rule.trans (by rw [← prim.autToPow_eq_modularCyclotomicCharacter (n:ℕ) ℚ (complexLift σ)])

end OggCES.J0.DyadicCharacter

