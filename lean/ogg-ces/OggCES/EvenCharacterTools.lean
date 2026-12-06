import OggCES.EvenParabolicConstraints
import OggCES.DyadicRationalEigenfunction

/-! # Tools for two-primary characters at every level

The complex-valued eta multipliers `etaChar c w`, the quartic character of `η⁶`
restricted to `Γ₀(N)`, their congruence levels, and their compatibility with the
reflection `diag(-1,1)` (the complex-conjugation case of Galois compatibility). -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits DyadicCohomology
open scoped MatrixGroups

/-- The complex multiplier of the eta cube with exponents `3c`. -/
def etaChar {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) : Gamma0 N →* ℂˣ :=
  (rootsOfUnity 8 ℂ).subtype.comp (etaTwistMultiplier c w)

theorem etaChar_apply {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) :
    etaChar c w g = (etaTwistMultiplier c w g : ℂˣ) := rfl

/-- The character of `η⁶` restricted to `Γ₀(N)`. -/
def quarticAt (N : ℕ) : Gamma0 N →* ℂˣ := etaSixCharacter.comp (Gamma0 N).subtype

theorem congruence_mono {N m m' : ℕ} {A : Type*} [Group A] {χ : Gamma0 N →* A}
    (h : CongruenceAt m χ) (d : m ∣ m') : CongruenceAt m' χ :=
  fun g hg ↦ h g (TraceCongruence.gamma_anti d hg)

theorem congruence_mul {N m : ℕ} {A : Type*} [CommGroup A] {χ ψ : Gamma0 N →* A}
    (h1 : CongruenceAt m χ) (h2 : CongruenceAt m ψ) : CongruenceAt m (χ * ψ) := by
  intro g hg
  rw [MonoidHom.mul_apply, h1 g hg, h2 g hg, one_mul]

theorem congruence_inv {N m : ℕ} {A : Type*} [CommGroup A] {χ : Gamma0 N →* A}
    (h : CongruenceAt m χ) : CongruenceAt m χ⁻¹ := by
  intro g hg
  rw [MonoidHom.inv_apply, h g hg, inv_one]

theorem congruence_pow {N m : ℕ} {A : Type*} [CommGroup A] {χ : Gamma0 N →* A}
    (h : CongruenceAt m χ) (n : ℕ) : CongruenceAt m (χ^n) := by
  intro g hg
  rw [MonoidHom.pow_apply, h g hg, one_pow]

theorem quarticAt_congruence (N : ℕ) : CongruenceAt 4 (quarticAt N) := by
  intro g hg
  apply Units.ext
  change Complex.I^(quarticExponent g.val).val = 1
  simp [quartic_principal hg]

theorem etaChar_congruence {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ m : ℕ, 0 < m ∧ CongruenceAt m (etaChar c w) := by
  obtain ⟨m, mp, h⟩ := etaTwistMultiplier_congruence np c w
  exact ⟨m, mp, fun g hg ↦ by rw [etaChar_apply, h g hg]; rfl⟩

theorem quarticAt_reflect (N : ℕ) : (quarticAt N).comp (reflectGammaZero N) = (quarticAt N)⁻¹ :=
  MonoidHom.ext fun g ↦ DFunLike.congr_fun (modular_reflection etaSixCharacter) g.val

theorem quarticAt_negative (N : ℕ) : quarticAt N (negativeId N) = -1 :=
  etaSixCharacter_negative

theorem quarticAt_sq (N : ℕ) (g : Gamma0 N) : (quarticAt N g)^2 = signCharacter ℂ g.val :=
  etaSixCharacter_square g.val

theorem etaChar_negative {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    etaChar c w (negativeId N) = 1 := etaTwistMultiplier_negative c w

theorem etaChar_eighth {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) :
    (etaChar c w g)^8 = 1 := (etaTwistMultiplier c w g).property

/-- The multiplier of an eta cube is compatible with complex conjugation: the eta
cube has rational Fourier coefficients. -/
theorem etaChar_reflect {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    (etaChar c w).comp (reflectGammaZero N) = (etaChar c w)⁻¹ := by
  let x := (etaTwistGenerator np c w).value
  have nx : x ≠ 0 := etaTwistGenerator_ne_zero np c w
  have mu8 (g : Gamma0 N) : (etaDyadicScalar c w g)^8 = 1 :=
    Subtype.ext (etaChar_eighth c w g)
  have fixed : x^8 ∈ slashFixed (Gamma0 N) := by
    intro g hg
    rw [map_pow, etaTwistGenerator_slash np c w ⟨g, hg⟩, mul_pow, ← Units.val_pow_eq_pow_val,
      ← map_pow, mu8, map_one, Units.val_one, one_mul]
  have conj : towerConjugation x = x := Subtype.ext (etaTwistGenerator_fixed np c w complexConjugation)
  obtain ⟨χ, m, _, _, ref, _, lx⟩ := character_of_rational_tower_power (by decide : 0 < 8) x nx fixed conj
  have eq : χ = etaChar c w := by
    ext g
    have h1 := lx g
    have h2 := congrArg Subtype.val (etaTwistGenerator_slash np c w g)
    have nxv : x.val ≠ 0 := fun e ↦ nx (Subtype.ext e)
    change (modularSlash g.val x).val = (towerMu (etaDyadicScalar c w g)).val.val * x.val at h2
    rw [towerMu_expansion] at h2
    rw [h2] at h1
    have := mul_right_cancel₀ nxv h1
    exact (HahnSeries.C_injective this).symm
  rw [← eq]
  exact ref

end OggCES.J0.DyadicCharacter
