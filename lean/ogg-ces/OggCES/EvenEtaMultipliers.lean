import OggCES.EvenTwistedDescent
import OggCES.LevelTwoEtaCharacterBasis
import OggCES.DyadicCharacterEtaRealization

/-! # Multipliers of weight-zero eta cubes at every level

`etaTwistMultiplier c w` is the actual multiplier of the eta product with exponents
`3c` on `Γ₀(N)`, characterized by the transformation law. It is additive in `c`, and
for the two basic quotients it is the level-two multiplier `θ₂` of `(η(z)/η(2z))³`
and the Jacobi multiplier of `(η(z)/η(tz))³` for odd `t`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits UpperHalfPlane
open scoped MatrixGroups

private def basePoint : ℍ := ⟨Complex.I, by simp⟩

theorem etaTwist_ne_zero (N : ℕ) (c : ℕ → ℤ) (z : ℍ) : etaTwist N c z ≠ 0 :=
  etaProduct_ne_zero N (fun d ↦ 3*c d) z

/-- The multiplier is determined by the transformation law at a single point. -/
theorem etaTwistMultiplier_eq_of_transform {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (g : Gamma0 N) (u : ℂˣ) (z : ℍ) (h : etaTwist N c (g.val • z) = (u : ℂ) * etaTwist N c z) :
    (etaTwistMultiplier c w g : ℂˣ) = u := by
  apply Units.ext
  apply mul_right_cancel₀ (etaTwist_ne_zero N c z)
  rw [← etaTwist_transform_all c w g z, h]

theorem etaTwistMultiplier_add {N : ℕ} (a b : ℕ → ℤ) (ha : ∑ d ∈ N.divisors, a d = 0)
    (hb : ∑ d ∈ N.divisors, b d = 0) (g : Gamma0 N) :
    (etaTwistMultiplier (a+b) (twistWeight_add ha hb) g : ℂˣ) =
      (etaTwistMultiplier a ha g : ℂˣ) * (etaTwistMultiplier b hb g : ℂˣ) := by
  apply etaTwistMultiplier_eq_of_transform _ _ g _ basePoint
  rw [etaTwist_add, etaTwist_add, etaTwist_transform_all a ha, etaTwist_transform_all b hb, Units.val_mul]
  ring

theorem etaTwistMultiplier_congr {N : ℕ} {a b : ℕ → ℤ} (h : a = b) (ha : ∑ d ∈ N.divisors, a d = 0)
    (hb : ∑ d ∈ N.divisors, b d = 0) (g : Gamma0 N) :
    (etaTwistMultiplier a ha g : ℂˣ) = (etaTwistMultiplier b hb g : ℂˣ) := by
  subst h
  rfl

theorem etaTwistMultiplier_nsmul {N : ℕ} (a : ℕ → ℤ) (ha : ∑ d ∈ N.divisors, a d = 0) (n : ℕ)
    (hn : ∑ d ∈ N.divisors, (n • a) d = 0) (g : Gamma0 N) :
    (etaTwistMultiplier (n • a) hn g : ℂˣ) = (etaTwistMultiplier a ha g : ℂˣ)^n := by
  induction n with
  | zero =>
    apply etaTwistMultiplier_eq_of_transform _ _ g _ basePoint
    have z0 (z : ℍ) : etaTwist N (0 • a) z = 1 := by
      simp [etaTwist, etaProduct]
    rw [z0, z0]
    simp
  | succ n ih =>
    have hn' : ∑ d ∈ N.divisors, (n • a) d = 0 := by
      simp only [Pi.smul_apply]
      rw [← Finset.smul_sum, ha, smul_zero]
    rw [etaTwistMultiplier_congr (succ_nsmul a n) hn (twistWeight_add hn' ha) g,
      etaTwistMultiplier_add _ _ hn' ha, ih hn', pow_succ]

/-- On `-1` every eta multiplier is trivial, since `-1` fixes every point. -/
theorem etaTwistMultiplier_negative {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    (etaTwistMultiplier c w (negativeId N) : ℂˣ) = 1 := by
  have fixed : (negativeId N).val • basePoint = basePoint := (SL_neg_smul 1 basePoint).trans (one_smul _ _)
  rw [etaTwistMultiplier_at_fixed_point c w (negativeId N) fixed]
  rfl

/-! ### The two basic quotients -/

theorem pair_weight {N t : ℕ} (np : 0 < N) (tN : t ∣ N) : ∑ d ∈ N.divisors, pair 1 t d = 0 :=
  pair_sum (Nat.mem_divisors.mpr ⟨one_dvd _, np.ne'⟩) (Nat.mem_divisors.mpr ⟨tN, np.ne'⟩)

theorem cubeEta_one (z : ℍ) : cubeEta 1 z = 1 := by
  have ne : ModularForm.eta (z:ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  simp only [cubeEta, etaRatio, Nat.cast_one, one_mul, div_self ne, one_pow]

theorem etaTwist_pair {N t : ℕ} (np : 0 < N) (tN : t ∣ N) (t1 : t ≠ 1) (z : ℍ) :
    etaTwist N (pair 1 t) z = cubeEta t z := by
  rw [etaTwist_eq_product (pair 1 t) (pair_weight np tN) z]
  have one : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, np.ne'⟩
  have tm : t ∈ N.divisors := Nat.mem_divisors.mpr ⟨tN, np.ne'⟩
  rw [← Finset.prod_erase_mul _ _ tm, ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨fun h ↦ t1 h.symm, one⟩)]
  rw [Finset.prod_eq_one]
  · simp [pair, t1, Ne.symm t1, cubeEta_one]
  · intro d hd
    have h1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have ht : d ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    simp [pair, h1, ht]

/-- The multiplier of `(η(z)/η(2z))³` on `Γ₀(N)`, `2 ∣ N`, is the restriction of `θ₂`. -/
theorem etaTwistMultiplier_pair_two {N : ℕ} (np : 0 < N) (two : 2 ∣ N)
    (w : ∑ d ∈ N.divisors, pair 1 2 d = 0) (g : Gamma0 N) :
    (etaTwistMultiplier (pair 1 2) w g : ℂˣ) = levelTwoEtaCharacter (gammaAtDivisor two g) := by
  apply etaTwistMultiplier_eq_of_transform _ _ g _ basePoint
  rw [etaTwist_pair np two (by decide), etaTwist_pair np two (by decide)]
  exact levelTwo_eta_transform (gammaAtDivisor two g) basePoint

/-- The multiplier of `(η(z)/η(tz))³` on `Γ₀(N)`, `t ∣ N` odd. -/
theorem etaTwistMultiplier_pair_odd {N t : ℕ} [NeZero t] (np : 0 < N) (tN : t ∣ N) (ot : Odd t)
    (t1 : t ≠ 1) (w : ∑ d ∈ N.divisors, pair 1 t d = 0) (g : Gamma0 N) :
    (etaTwistMultiplier (pair 1 t) w g : ℂˣ) = etaCubeJacobiCharacter t (gammaAtDivisor tN g) := by
  apply etaTwistMultiplier_eq_of_transform _ _ g _ basePoint
  rw [etaTwist_pair np tN t1, etaTwist_pair np tN t1]
  exact eta_cube_jacobi_transformation ot (gammaAtDivisor tN g) basePoint

end OggCES.J0.DyadicCharacter
