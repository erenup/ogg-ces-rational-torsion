import OggCES.LevelTwoEtaCharacterBasis
import OggCES.AllLevelTwistTowerArithmetic
import OggCES.DyadicDeterminantEta

/-! # Determinant reciprocity for the dyadic character group of Γ₀(2) -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup CubicCharacter DyadicCohomology TernaryUnits PadicDisc
open scoped MatrixGroups

/-- On any principal layer through which its multiplier factors, a cubic eta
product with rational Fourier expansion satisfies coefficient reciprocity. -/
theorem etaTwist_determinant_galois {N : ℕ} (np : 0 < N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) {n : ℕ+} (dvd : N ∣ (n : ℕ))
    (per : CongruenceAt n ((rootsOfUnity 8 ℂ).subtype.comp (etaTwistMultiplier c w)))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) {g h : Gamma0 N}
    (rel : determinantConjugate (levelDeterminant n σ) g.val h.val) :
    complexLift σ (((etaTwistMultiplier c w g).val : ℂˣ) : ℂ) = ((etaTwistMultiplier c w h).val : ℂ) := by
  let x := (etaTwistGenerator np c w).value
  have principal : x ∈ principalFixed n := by
    intro m hm
    let t : Gamma0 N := ⟨m, Gamma0_mem.mpr (Gamma_mem.mp (TraceCongruence.gamma_anti dvd hm)).2.2.1⟩
    have trivial : etaDyadicScalar c w t = 1 := Subtype.ext (per t hm)
    have slash := etaTwistGenerator_slash np c w t
    rw [trivial, map_one, Units.val_one, one_mul] at slash
    exact slash
  have fixed : towerGalois σ x = x := by
    apply Subtype.ext
    rw [towerGalois_val]
    exact etaTwistGenerator_fixed np c w (complexLift σ).toRingEquiv
  have eqn := full_reciprocity_at_level σ rel principal
  change towerGalois σ (modularSlash g.val x) = modularSlash h.val (towerGalois σ x) at eqn
  rw [fixed, show modularSlash g.val x = (towerMu (etaDyadicScalar c w g)).val*x
      from etaTwistGenerator_slash np c w g,
    show modularSlash h.val x = (towerMu (etaDyadicScalar c w h)).val*x
      from etaTwistGenerator_slash np c w h, map_mul, fixed, tower_galois_mu] at eqn
  have v := congrArg Subtype.val (mul_right_cancel₀ (etaTwistGenerator_ne_zero np c w) eqn)
  rw [towerMu_expansion, towerMu_expansion] at v
  exact HahnSeries.C_injective v

/-- The determinant law for the analytic multiplier of (η(z)/η(2z))³. -/
theorem levelTwo_eta_determinant {n : ℕ+} (hn : 16 ∣ (n : ℕ))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) {g h : Gamma0 2}
    (rel : determinantConjugate (levelDeterminant n σ) g.val h.val) :
    complexLift σ (levelTwoEtaCharacter g : ℂ) = (levelTwoEtaCharacter h : ℂ) := by
  have w : ∑ d ∈ (2:ℕ).divisors, pair 1 2 d = 0 := pair_sum (by decide) (by decide)
  exact etaTwist_determinant_galois (by decide : 0 < 2) (pair 1 2) w ((by decide : 2 ∣ 16).trans hn)
    (fun t ht ↦ levelTwo_eta_level16 t (TraceCongruence.gamma_anti hn ht)) σ rel

/-- Every character of the finite dyadic image satisfies determinant reciprocity. -/
theorem levelTwo_character_determinant {f : ℕ} (χ : Gamma0 2 →* ℂˣ) (per : CongruenceAt (2^f) χ)
    {n : ℕ+} (hn : 16 ∣ (n : ℕ)) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    {g h : Gamma0 2} (rel : determinantConjugate (levelDeterminant n σ) g.val h.val) :
    complexLift σ (χ g : ℂ) = (χ h : ℂ) := by
  obtain ⟨⟨i,j⟩, rfl, _⟩ := levelTwo_eta_basis χ per
  change complexLift σ ((levelTwoEtaCharacter g : ℂ)^i.val * (etaSixCharacter g.val : ℂ)^j.val) =
    (levelTwoEtaCharacter h : ℂ)^i.val * (etaSixCharacter h.val : ℂ)^j.val
  rw [map_mul, map_pow, map_pow, levelTwo_eta_determinant hn σ rel,
    eta_six_determinant_galois ((by decide : 4 ∣ 16).trans hn) σ rel]

end OggCES.J0.DyadicCharacter

