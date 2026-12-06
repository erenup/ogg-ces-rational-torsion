import OggCES.EvenCharacterTools
import OggCES.CDTIharaAmalgam

/-! # Multipliers of the dilated quotients `(η(δz)/η(2δz))³`

On `Γ₀(N)` with `2δ ∣ N`, the multiplier of `(η(δz)/η(2δz))³` at `g = (a b; c d)` is the
level-two multiplier `θ₂` at `(a, δb; c/δ, d) ∈ Γ₀(2)`. Its values at `T` and at
`L = (1 0; N 1)` are `ζ^δ` and `ζ^{N/(2δ)}`, where `ζ = θ₂(T)` is a primitive eighth root
of unity. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits UpperHalfPlane
open scoped MatrixGroups

theorem etaTwist_pair_dilated {N δ : ℕ} (np : 0 < N) (δp : 0 < δ) (h2 : 2*δ ∣ N) (z : ℍ) :
    etaTwist N (pair δ (2*δ)) z = cubeEta 2 (dilatePoint δ δp z) := by
  have dδ : δ ∈ N.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_left δ 2).trans h2, np.ne'⟩
  have d2δ : 2*δ ∈ N.divisors := Nat.mem_divisors.mpr ⟨h2, np.ne'⟩
  have ne : δ ≠ 2*δ := by omega
  change ∏ d ∈ N.divisors, ModularForm.eta ((d:ℂ)*(z:ℂ))^(3*pair δ (2*δ) d) = _
  rw [← Finset.prod_erase_mul _ _ d2δ, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨ne, dδ⟩)]
  rw [Finset.prod_eq_one]
  · simp only [pair, if_true, ne, Ne.symm ne, if_false]
    change _ = (ModularForm.eta ((dilatePoint δ δp z : ℍ) : ℂ) /
      ModularForm.eta ((2:ℕ) * ((dilatePoint δ δp z : ℍ) : ℂ)))^3
    rw [show ((dilatePoint δ δp z : ℍ) : ℂ) = (δ:ℂ)*z from rfl,
      show ((2:ℕ):ℂ) * ((δ:ℂ)*z) = ((2*δ:ℕ):ℂ)*z by push_cast; ring]
    simp [_root_.zpow_neg, div_eq_mul_inv]
    rw [mul_pow, inv_pow]
  · intro d hd
    have h1 : d ≠ δ := (Finset.mem_erase.mp hd).1
    have h2' : d ≠ 2*δ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    simp [pair, h1, h2']

/-- The multiplier of `(η(δz)/η(2δz))³` through the dilation relation. -/
theorem etaTwistMultiplier_pair_dilated {N δ : ℕ} (np : 0 < N) (δp : 0 < δ) (h2 : 2*δ ∣ N)
    (w : ∑ d ∈ N.divisors, pair δ (2*δ) d = 0) (g : Gamma0 N) (h : Gamma0 2)
    (rel : DilationRel δ g.val h.val) :
    (etaTwistMultiplier (pair δ (2*δ)) w g : ℂˣ) = levelTwoEtaCharacter h := by
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply etaTwistMultiplier_eq_of_transform _ _ g _ z
  rw [etaTwist_pair_dilated np δp h2, etaTwist_pair_dilated np δp h2,
    CDT.Ihara.dilation_smul δp rel z]
  exact levelTwo_eta_transform h _

theorem pair_dilated_weight {N δ : ℕ} (np : 0 < N) (δp : 0 < δ) (h2 : 2*δ ∣ N) :
    ∑ d ∈ N.divisors, pair δ (2*δ) d = 0 :=
  pair_sum (Nat.mem_divisors.mpr ⟨(dvd_mul_left δ 2).trans h2, np.ne'⟩) (Nat.mem_divisors.mpr ⟨h2, np.ne'⟩)

/-- The primitive eighth root `θ₂(T)`. -/
def zetaEight : ℂˣ := levelTwoEtaCharacter (translation 2)

theorem zetaEight_primitive : IsPrimitiveRoot zetaEight 8 :=
  IsPrimitiveRoot.coe_units_iff.mp levelTwo_eta_translation_primitive

theorem levelTwo_lower : levelTwoEtaCharacter (lowerGenerator 2) = zetaEight := by
  have lower : lowerGenerator 2 = ellipticTwo * translation 2 := by simp [ellipticTwo]
  rw [lower, map_mul, levelTwo_eta_elliptic, one_mul]
  rfl

theorem dilatedTheta_T {N δ : ℕ} (np : 0 < N) (δp : 0 < δ) (h2 : 2*δ ∣ N) :
    etaChar (pair δ (2*δ)) (pair_dilated_weight np δp h2) (translation N) = zetaEight^δ := by
  rw [etaChar_apply, etaTwistMultiplier_pair_dilated np δp h2 _ (translation N) (translation 2 ^ δ)]
  · rw [map_pow]; rfl
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [translation, ← zpow_natCast, ModularGroup.coe_T_zpow, ModularGroup.coe_T]

theorem dilatedTheta_L {N δ : ℕ} (np : 0 < N) (δp : 0 < δ) (h2 : 2*δ ∣ N) :
    etaChar (pair δ (2*δ)) (pair_dilated_weight np δp h2) (lowerGenerator N) = zetaEight^(N/(2*δ)) := by
  obtain ⟨k, hk⟩ := h2
  have hNδ : N / δ = 2 * k := by rw [hk]; rw [show 2*δ*k = δ*(2*k) by ring, Nat.mul_div_cancel_left _ δp]
  have hk' : N / (2*δ) = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
  rw [etaChar_apply, etaTwistMultiplier_pair_dilated np δp ⟨k, hk⟩ _ (lowerGenerator N) (lowerGenerator 2 ^ k),
    map_pow, levelTwo_lower, hk']
  have e : ((lowerGenerator 2 ^ k : Gamma0 2) : SL(2,ℤ)) = (lowerGenerator (2*k) : SL(2,ℤ)) :=
    (lower_multiple 2 k).symm
  have hl (M : ℕ) : ((lowerGenerator M : Gamma0 M) : SL(2,ℤ)).val = !![1, 0; (M:ℤ), 1] := by
    change !![1, 0; (M:ℤ) * Multiplicative.toAdd (Multiplicative.ofAdd (1:ℤ)), 1] = _
    simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e, hl] <;> simp [hk] <;> ring

end OggCES.J0.DyadicCharacter
