import OggCES.EvenDilatedTheta
import OggCES.EvenLevelTwoRealization

/-! # Explicit two-primary characters at levels four and eight

* `ζ = θ₂(T)` satisfies `ζ² = -i`.
* On `Γ₀(4)`, the character `ψ₂` of `η⁶` is `φ₄(d)` times the multiplier of
  `(η(z)/η(2z))^{18} (η(2z)/η(4z))^{12}`, with `φ₄` the nontrivial character of `(ℤ/4)ˣ`
  (paper, Remark char2a(1)).
* On `Γ₀(8)`, the multiplier of `v₈ = (η(z)²η(2z)/(η(4z)η(8z)²))³` is a character `ϕ₈`
  of the lower right entry modulo eight, with `ϕ₈(5) = -1` (paper, Lemma char2a(d)).
* Eta multipliers of exponents supported on the divisors of `d ∣ N` restrict from level `d`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits UpperHalfPlane
  DyadicCohomology
open scoped MatrixGroups

/-! ### Arithmetic of `ζ` -/

theorem zetaEight_eighth : zetaEight ^ 8 = 1 := levelTwo_eta_eighth _

theorem zetaEight_sq : ((zetaEight ^ 2 : ℂˣ) : ℂ) = -Complex.I := by
  rw [Units.val_pow_eq_pow_val]
  change (levelTwoEtaCharacter (translation 2) : ℂ)^2 = _
  rw [levelTwo_eta_translation, inv_pow]
  have h : RationalTranslation.phase 8 ^ 2 = Complex.I := by
    unfold RationalTranslation.phase Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  rw [h, Complex.inv_I]

theorem pow_congr_eight {ζ : ℂˣ} (h : ζ^8 = 1) {a b : ℕ} (hab : a % 8 = b % 8) : ζ^a = ζ^b := by
  rw [← Nat.mod_add_div a 8, ← Nat.mod_add_div b 8, pow_add, pow_add, pow_mul, pow_mul, h, one_pow, one_pow, hab]

theorem levelTwo_value (g : Gamma0 2) (k : ℕ) (hk : octicExponent g = (k : ZMod 8)) :
    levelTwoEtaCharacter g = zetaEight ^ k := by
  rw [levelTwo_eta_octic]
  change (residuePower zetaEight zetaEight_eighth (octicExponent g)).toMul = _
  have hi : octicExponent g = ((k : ℤ) : ZMod 8) := by simpa only [Int.cast_natCast] using hk
  rw [hi]
  exact (residuePower_intCast zetaEight zetaEight_eighth (k : ℤ)).trans (zpow_natCast _ _)

/-! ### Additivity of `etaChar` -/

theorem etaChar_add {N : ℕ} {a b : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0)
    (hab : ∑ d ∈ N.divisors, (a + b) d = 0) (g : Gamma0 N) :
    etaChar (a + b) hab g = etaChar a ha g * etaChar b hb g := by
  rw [etaChar_apply, etaChar_apply, etaChar_apply,
    etaTwistMultiplier_congr rfl hab (twistWeight_add ha hb) g, etaTwistMultiplier_add a b ha hb]

theorem etaChar_nsmul {N : ℕ} {a : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d = 0) (n : ℕ)
    (hn : ∑ d ∈ N.divisors, (n • a) d = 0) (g : Gamma0 N) :
    etaChar (n • a) hn g = (etaChar a ha g)^n := by
  rw [etaChar_apply, etaChar_apply, etaTwistMultiplier_nsmul a ha n hn]

theorem weight_add {N : ℕ} {a b : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d = 0) (hb : ∑ d ∈ N.divisors, b d = 0) :
    ∑ d ∈ N.divisors, (a + b) d = 0 := twistWeight_add ha hb

theorem weight_nsmul {N : ℕ} {a : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d = 0) (n : ℕ) :
    ∑ d ∈ N.divisors, (n • a) d = 0 := by
  simp only [Pi.smul_apply]
  rw [← Finset.smul_sum, ha, smul_zero]

/-! ### Restriction from a divisor of the level -/

theorem etaTwist_restrict {N d : ℕ} (np : 0 < N) (dN : d ∣ N) (c : ℕ → ℤ)
    (supp : ∀ δ, c δ ≠ 0 → δ ∣ d) (z : ℍ) : etaTwist N c z = etaTwist d c z := by
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dN np
  change ∏ δ ∈ N.divisors, ModularForm.eta ((δ:ℂ)*(z:ℂ))^(3*c δ) =
    ∏ δ ∈ d.divisors, ModularForm.eta ((δ:ℂ)*(z:ℂ))^(3*c δ)
  symm
  apply Finset.prod_subset (Nat.divisors_subset_of_dvd np.ne' dN)
  intro δ _ hδ
  have : c δ = 0 := by
    by_contra h
    exact hδ (Nat.mem_divisors.mpr ⟨supp δ h, dp.ne'⟩)
  simp [this]

theorem weight_restrict {N d : ℕ} (np : 0 < N) (dN : d ∣ N) (c : ℕ → ℤ)
    (supp : ∀ δ, c δ ≠ 0 → δ ∣ d) (w : ∑ δ ∈ d.divisors, c δ = 0) : ∑ δ ∈ N.divisors, c δ = 0 := by
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dN np
  rw [← w]
  symm
  apply Finset.sum_subset (Nat.divisors_subset_of_dvd np.ne' dN)
  intro δ _ hδ
  by_contra h
  exact hδ (Nat.mem_divisors.mpr ⟨supp δ h, dp.ne'⟩)

theorem etaChar_restrict {N d : ℕ} (np : 0 < N) (dN : d ∣ N) (c : ℕ → ℤ)
    (supp : ∀ δ, c δ ≠ 0 → δ ∣ d) (wd : ∑ δ ∈ d.divisors, c δ = 0) (wN : ∑ δ ∈ N.divisors, c δ = 0)
    (g : Gamma0 N) : etaChar c wN g = etaChar c wd (gammaAtDivisor dN g) := by
  rw [etaChar_apply, etaChar_apply]
  apply etaTwistMultiplier_eq_of_transform _ _ g _ ⟨Complex.I, by simp⟩
  rw [etaTwist_restrict np dN c supp, etaTwist_restrict np dN c supp]
  exact etaTwist_transform_all c wd (gammaAtDivisor dN g) _

theorem quarticAt_restrict {N d : ℕ} (dN : d ∣ N) (g : Gamma0 N) :
    quarticAt N g = quarticAt d (gammaAtDivisor dN g) := rfl

theorem pair_support {a b δ : ℕ} (h : pair a b δ ≠ 0) : δ = a ∨ δ = b := by
  unfold pair at h
  by_contra hn
  push Not at hn
  simp [hn.1, hn.2] at h

theorem diagonalUnit_negative (N : ℕ) : diagonalUnit N (negativeId N) = -1 := by
  apply Units.ext
  change (((negativeId N).val 1 1 : ℤ) : ZMod N) = -1
  change (((-1 : SL(2,ℤ)) 1 1 : ℤ) : ZMod N) = -1
  simp [SpecialLinearGroup.coe_neg]

theorem etaChar_congr {N : ℕ} {a b : ℕ → ℤ} (h : a = b) (ha : ∑ d ∈ N.divisors, a d = 0)
    (hb : ∑ d ∈ N.divisors, b d = 0) (g : Gamma0 N) : etaChar a ha g = etaChar b hb g := by
  subst h; rfl

/-! ### Level four -/

theorem d21_4 : 2*1 ∣ 4 := ⟨2, rfl⟩
theorem d22_4 : 2*2 ∣ 4 := ⟨1, rfl⟩
theorem d21_8 : 2*1 ∣ 8 := ⟨4, rfl⟩
theorem d22_8 : 2*2 ∣ 8 := ⟨2, rfl⟩
theorem d24_8 : 2*4 ∣ 8 := ⟨1, rfl⟩

/-- Exponents of `(η(z)/η(2z))^{18} (η(2z)/η(4z))^{12}`. -/
def cFour : ℕ → ℤ := 6 • pair 1 2 + 4 • pair 2 4

theorem cFour_support (δ : ℕ) (h : cFour δ ≠ 0) : δ ∣ 4 := by
  unfold cFour at h
  simp only [Pi.add_apply, Pi.smul_apply] at h
  by_cases h1 : pair 1 2 δ = 0
  · rw [h1] at h
    have h2 : pair 2 4 δ ≠ 0 := fun e ↦ h (by rw [e]; simp)
    rcases pair_support h2 with rfl | rfl <;> decide
  · rcases pair_support h1 with rfl | rfl <;> decide

theorem cFour_weight {N : ℕ} (np : 0 < N) (four : 4 ∣ N) : ∑ δ ∈ N.divisors, cFour δ = 0 :=
  weight_add (weight_nsmul (pair_dilated_weight (δ := 1) np one_pos (d21_4.trans four)) 6)
    (weight_nsmul (pair_dilated_weight (δ := 2) np two_pos (d22_4.trans four)) 4)

theorem cFour_split {N : ℕ} (np : 0 < N) (four : 4 ∣ N) (g : Gamma0 N) :
    etaChar cFour (cFour_weight np four) g =
      (etaChar (pair 1 (2*1)) (pair_dilated_weight np one_pos (d21_4.trans four)) g)^6 *
      (etaChar (pair 2 (2*2)) (pair_dilated_weight np two_pos (d22_4.trans four)) g)^4 := by
  have w1 := pair_dilated_weight (δ := 1) np one_pos (d21_4.trans four)
  have w2 := pair_dilated_weight (δ := 2) np two_pos (d22_4.trans four)
  rw [etaChar_congr (show cFour = 6 • pair 1 (2*1) + 4 • pair 2 (2*2) from rfl) _
      (weight_add (weight_nsmul w1 6) (weight_nsmul w2 4)),
    etaChar_add (weight_nsmul w1 6) (weight_nsmul w2 4), etaChar_nsmul w1, etaChar_nsmul w2]

theorem cFour_values {N : ℕ} (np : 0 < N) (four : 4 ∣ N) :
    etaChar cFour (cFour_weight np four) (translation N) = zetaEight^14 ∧
      etaChar cFour (cFour_weight np four) (lowerGenerator N) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [cFour_split np four, dilatedTheta_T np one_pos (d21_4.trans four), dilatedTheta_T np two_pos (d22_4.trans four),
      ← pow_mul, ← pow_mul, ← pow_add]
    rfl
  · rw [cFour_split np four, dilatedTheta_L np one_pos (d21_4.trans four), dilatedTheta_L np two_pos (d22_4.trans four),
      ← pow_mul, ← pow_mul, ← pow_add,
      pow_congr_eight zetaEight_eighth (b := 0), pow_zero]
    obtain ⟨t, rfl⟩ := four
    omega

theorem quarticAt_lower_four {N : ℕ} (four : 4 ∣ N) : quarticAt N (lowerGenerator N) = 1 := by
  obtain ⟨t, rfl⟩ := four
  have e : ((lowerGenerator (4*t) : Gamma0 (4*t)) : SL(2,ℤ)) =
      ((lowerGenerator 2 ^ (2*t) : Gamma0 2) : SL(2,ℤ)) := by
    rw [show 4*t = 2*(2*t) by ring]
    exact lower_multiple 2 (2*t)
  change etaSixCharacter ((lowerGenerator (4*t) : Gamma0 (4*t)) : SL(2,ℤ)) = 1
  rw [e, Subgroup.coe_pow, map_pow]
  have h : etaSixCharacter (lowerGenerator 2 : SL(2,ℤ)) = -1 := by
    apply Units.ext
    change (levelTwoQuartic (lowerGenerator 2) : ℂ) = -1
    rw [lowerGenerator_two, map_mul, Units.val_mul, levelTwo_quartic_elliptic, levelTwo_quartic_translation,
      Complex.I_mul_I]
  rw [h, pow_mul, neg_one_sq, one_pow]

theorem neg_I_cube : (-Complex.I)^3 = Complex.I := by
  rw [show (3:ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]
  ring

/-- Paper, Remark char2a(1): `ψ₂ = φ₄(d) · θ` on `Γ₀(4)`. -/
theorem quartic_four : ∃ φ₄ : (ZMod 4)ˣ →* ℂˣ, φ₄ (-1) = -1 ∧
    ∀ g : Gamma0 4, quarticAt 4 g = φ₄ (diagonalUnit 4 g) * etaChar cFour (cFour_weight (by decide) dvd_rfl) g := by
  have np : (0:ℕ) < 4 := by decide
  let θ := etaChar cFour (cFour_weight np dvd_rfl)
  let R := quarticAt 4 * θ⁻¹
  obtain ⟨θT, θL⟩ := cFour_values np dvd_rfl
  have RT : R (translation 4) = 1 := by
    change quarticAt 4 (translation 4) * (θ (translation 4))⁻¹ = 1
    rw [θT, pow_congr_eight zetaEight_eighth (b := 2*3) (by decide), pow_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, quarticAt_translation, Units.val_pow_eq_pow_val, zetaEight_sq,
      neg_I_cube, Units.val_one, mul_inv_cancel₀ Complex.I_ne_zero]
  have RL : R (lowerGenerator 4) = 1 := by
    change quarticAt 4 (lowerGenerator 4) * (θ (lowerGenerator 4))⁻¹ = 1
    rw [θL, quarticAt_lower_four dvd_rfl, inv_one, mul_one]
  obtain ⟨mθ, mθp, perθ⟩ := etaChar_congruence np cFour (cFour_weight np dvd_rfl)
  have per : CongruenceAt (4*mθ) R :=
    congruence_mul (congruence_mono (quarticAt_congruence 4) (dvd_mul_right 4 mθ))
      (congruence_inv (congruence_mono perθ (dvd_mul_left mθ 4)))
  obtain ⟨φ, hφ⟩ := character_of_trivial_parabolics np (by positivity) R per RT RL
  refine ⟨φ, ?_, fun g ↦ ?_⟩
  · have e := DFunLike.congr_fun hφ (negativeId 4)
    rw [MonoidHom.comp_apply, diagonalUnit_negative] at e
    rw [e]
    change quarticAt 4 (negativeId 4) * (θ (negativeId 4))⁻¹ = -1
    rw [quarticAt_negative, show θ (negativeId 4) = 1 from etaChar_negative _ _, inv_one, mul_one]
  · have e := DFunLike.congr_fun hφ g
    rw [MonoidHom.comp_apply] at e
    rw [e]
    change quarticAt 4 g = quarticAt 4 g * (θ g)⁻¹ * θ g
    rw [inv_mul_cancel_right]

/-! ### Level eight -/

/-- Exponents of `v₈ = (η(z)²η(2z)/(η(4z)η(8z)²))³`. -/
def cEight : ℕ → ℤ := 2 • pair 1 2 + 3 • pair 2 4 + 2 • pair 4 8

theorem cEight_support (δ : ℕ) (h : cEight δ ≠ 0) : δ ∣ 8 := by
  unfold cEight at h
  simp only [Pi.add_apply, Pi.smul_apply] at h
  by_cases h1 : pair 1 2 δ = 0
  · by_cases h2 : pair 2 4 δ = 0
    · rw [h1, h2] at h
      have h3 : pair 4 8 δ ≠ 0 := fun e ↦ h (by rw [e]; simp)
      rcases pair_support h3 with rfl | rfl <;> decide
    · rcases pair_support h2 with rfl | rfl <;> decide
  · rcases pair_support h1 with rfl | rfl <;> decide

theorem cEight_weight {N : ℕ} (np : 0 < N) (eight : 8 ∣ N) : ∑ δ ∈ N.divisors, cEight δ = 0 :=
  weight_add (weight_add
    (weight_nsmul (pair_dilated_weight (δ := 1) np one_pos (d21_8.trans eight)) 2)
    (weight_nsmul (pair_dilated_weight (δ := 2) np two_pos (d22_8.trans eight)) 3))
    (weight_nsmul (pair_dilated_weight (δ := 4) np (by decide) (d24_8.trans eight)) 2)

theorem cEight_split {N : ℕ} (np : 0 < N) (eight : 8 ∣ N) (g : Gamma0 N) :
    etaChar cEight (cEight_weight np eight) g =
      (etaChar (pair 1 (2*1)) (pair_dilated_weight np one_pos (d21_8.trans eight)) g)^2 *
      (etaChar (pair 2 (2*2)) (pair_dilated_weight np two_pos (d22_8.trans eight)) g)^3 *
      (etaChar (pair 4 (2*4)) (pair_dilated_weight np (by decide) (d24_8.trans eight)) g)^2 := by
  have w1 := pair_dilated_weight (δ := 1) np one_pos (d21_8.trans eight)
  have w2 := pair_dilated_weight (δ := 2) np two_pos (d22_8.trans eight)
  have w4 := pair_dilated_weight (δ := 4) np (by decide) (d24_8.trans eight)
  rw [etaChar_congr (show cEight = 2 • pair 1 (2*1) + 3 • pair 2 (2*2) + 2 • pair 4 (2*4) from rfl) _
      (weight_add (weight_add (weight_nsmul w1 2) (weight_nsmul w2 3)) (weight_nsmul w4 2)),
    etaChar_add (weight_add (weight_nsmul w1 2) (weight_nsmul w2 3)) (weight_nsmul w4 2),
    etaChar_add (weight_nsmul w1 2) (weight_nsmul w2 3), etaChar_nsmul w1, etaChar_nsmul w2, etaChar_nsmul w4]

/-- The element `(13 8; 8 5)` of `Γ₀(8)`. -/
def eightWitness : Gamma0 8 :=
  ⟨⟨!![13, 8; 8, 5], by simp [Matrix.det_fin_two_of]⟩, by
    apply Gamma0_mem.mpr; change (((8:ℤ)) : ZMod 8) = 0; decide⟩

def witnessOne : Gamma0 2 :=
  ⟨⟨!![13, 8; 8, 5], by simp [Matrix.det_fin_two_of]⟩, by
    apply Gamma0_mem.mpr; change (((8:ℤ)) : ZMod 2) = 0; decide⟩

def witnessTwo : Gamma0 2 :=
  ⟨⟨!![13, 16; 4, 5], by simp [Matrix.det_fin_two_of]⟩, by
    apply Gamma0_mem.mpr; change (((4:ℤ)) : ZMod 2) = 0; decide⟩

def witnessFour : Gamma0 2 :=
  ⟨⟨!![13, 32; 2, 5], by simp [Matrix.det_fin_two_of]⟩, by
    apply Gamma0_mem.mpr; change (((2:ℤ)) : ZMod 2) = 0; decide⟩

theorem octic_witnessOne : octicExponent witnessOne = ((0:ℕ) : ZMod 8) := by decide
theorem octic_witnessTwo : octicExponent witnessTwo = ((6:ℕ) : ZMod 8) := by decide
theorem octic_witnessFour : octicExponent witnessFour = ((1:ℕ) : ZMod 8) := by decide

theorem rel_witnessOne : DilationRel 1 eightWitness.val witnessOne.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
theorem rel_witnessTwo : DilationRel 2 eightWitness.val witnessTwo.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
theorem rel_witnessFour : DilationRel 4 eightWitness.val witnessFour.val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- The unit `5` modulo eight. -/
def fiveEight : (ZMod 8)ˣ := ZMod.unitOfCoprime 5 (by decide)

theorem diagonalUnit_eightWitness : diagonalUnit 8 eightWitness = fiveEight := Units.ext (by decide)

theorem cEight_witness : etaChar cEight (cEight_weight (by decide) dvd_rfl) eightWitness = -1 := by
  have np : (0:ℕ) < 8 := by decide
  rw [cEight_split np dvd_rfl, etaChar_apply, etaChar_apply, etaChar_apply,
    etaTwistMultiplier_pair_dilated np one_pos d21_8 _ eightWitness witnessOne rel_witnessOne,
    etaTwistMultiplier_pair_dilated np two_pos d22_8 _ eightWitness witnessTwo rel_witnessTwo,
    etaTwistMultiplier_pair_dilated np (by decide) d24_8 _ eightWitness witnessFour rel_witnessFour,
    levelTwo_value _ _ octic_witnessOne, levelTwo_value _ _ octic_witnessTwo,
    levelTwo_value _ _ octic_witnessFour, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    pow_congr_eight zetaEight_eighth (b := 2*2) (by decide), pow_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, zetaEight_sq, neg_sq, Complex.I_sq, Units.val_neg, Units.val_one]

/-- Paper, Lemma char2a(d). -/
theorem eight_character : ∃ ϕ : (ZMod 8)ˣ →* ℂˣ, ϕ fiveEight = -1 ∧ ϕ (-1) = 1 ∧ (∀ u, ϕ u ^ 2 = 1) ∧
    ∀ g : Gamma0 8, etaChar cEight (cEight_weight (by decide) dvd_rfl) g = ϕ (diagonalUnit 8 g) := by
  have np : (0:ℕ) < 8 := by decide
  let θ := etaChar cEight (cEight_weight np dvd_rfl)
  have split := cEight_split np dvd_rfl
  have θT : θ (translation 8) = 1 := by
    change etaChar cEight _ _ = 1
    rw [split, dilatedTheta_T np one_pos d21_8, dilatedTheta_T np two_pos d22_8,
      dilatedTheta_T np (by decide) d24_8,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      pow_congr_eight zetaEight_eighth (b := 0) (by decide), pow_zero]
  have θL : θ (lowerGenerator 8) = 1 := by
    change etaChar cEight _ _ = 1
    rw [split, dilatedTheta_L np one_pos d21_8, dilatedTheta_L np two_pos d22_8,
      dilatedTheta_L np (by decide) d24_8,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      pow_congr_eight zetaEight_eighth (b := 0) (by decide), pow_zero]
  obtain ⟨mθ, mθp, perθ⟩ := etaChar_congruence np cEight (cEight_weight np dvd_rfl)
  obtain ⟨ϕ, hϕ⟩ := character_of_trivial_parabolics np mθp θ perθ θT θL
  have val (g : Gamma0 8) : θ g = ϕ (diagonalUnit 8 g) := (DFunLike.congr_fun hϕ g).symm
  have hrefl := etaChar_reflect np cEight (cEight_weight np dvd_rfl)
  refine ⟨ϕ, ?_, ?_, fun u ↦ ?_, val⟩
  · rw [← diagonalUnit_eightWitness, ← val]
    exact cEight_witness
  · rw [← diagonalUnit_negative, ← val]
    exact etaChar_negative _ _
  · obtain ⟨g, rfl⟩ := diagonalUnit_surjective np u
    have diag : diagonalUnit 8 (reflectGammaZero 8 g) = diagonalUnit 8 g := Units.ext rfl
    have e := DFunLike.congr_fun hrefl g
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply] at e
    change θ _ = (θ g)⁻¹ at e
    rw [val, val, diag] at e
    rw [pow_two]
    nth_rewrite 2 [e]
    exact mul_inv_cancel _

end OggCES.J0.DyadicCharacter
