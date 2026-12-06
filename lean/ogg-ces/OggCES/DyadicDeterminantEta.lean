import OggCES.DyadicDilationSquareDescent
import OggCES.DyadicCharacterEtaRealization
import OggCES.FullTowerReciprocity

/-! # Determinant reciprocity for the quartic eta character and dyadic constants -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceFourier CongruenceSubgroup DyadicCharacter CubicCharacter
open scoped MatrixGroups
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- Transport dyadic roots of unity by a coefficient automorphism. -/
def muTransport (σ : ℂ ≃+* ℂ) : Mu →* Mu where
  toFun a := ⟨Units.map σ.toMonoidHom a.val, by
    obtain ⟨k, hk⟩ := a.property
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem tower_galois_mu (σ : GalQ) (a : Mu) :
    towerGalois σ (towerMu a).val = (towerMu (muTransport (complexLift σ).toRingEquiv a)).val := by
  apply Subtype.ext
  rw [towerGalois_val, towerMu_expansion, towerMu_expansion]
  exact HahnSeries.map_single (Γ := ℚ) (a := 0) (r := (a.val : ℂ)) (complexLift σ).toRingHom.toZeroHom

theorem mu_conjugation (a : Mu) : muTransport complexConjugation a = a⁻¹ := by
  obtain ⟨j, hj⟩ := a.property
  apply Subtype.ext
  apply Units.ext
  change complexConjugation (a.val : ℂ) = ↑(a.val⁻¹)
  rw [Units.val_inv_eq_inv_val]
  exact (RCLike.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
    (show (a.val : ℂ)^(2^j) = 1 from congrArg Units.val hj) (by positivity))).symm

theorem det_relation_map {N n : ℕ} (dvd : n ∣ N) {d : (ZMod N)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : determinantConjugate (ZMod.unitsMap dvd d) g h := by
  obtain ⟨aa, bb, cc, dd⟩ := rel
  let F := ZMod.castHom dvd (ZMod n)
  have hd : F d.val = (ZMod.unitsMap dvd d).val := rfl
  exact ⟨by simpa only [map_intCast] using congrArg F aa,
    by simpa only [map_mul, map_intCast, hd] using congrArg F bb,
    by simpa only [map_mul, map_intCast, hd] using congrArg F cc,
    by simpa only [map_intCast] using congrArg F dd⟩

theorem det_relation_reverse {N : ℕ} {d : (ZMod N)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d⁻¹ g h) : determinantConjugate d h g := by
  obtain ⟨a, b, c, e⟩ := rel
  exact ⟨a.symm, by rw [← b, ← mul_assoc]; simp, by rw [c, ← mul_assoc]; simp, e.symm⟩

/-- A determinant lift preserves the upper-level subgroup and the full square-dilation
subgroup when the corresponding moduli divide the principal level. -/
theorem det_relation_gamma_zero {N M : ℕ} (dvd : M ∣ N) {d : (ZMod N)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : g ∈ Gamma0 M ↔ h ∈ Gamma0 M := by
  have e := (det_relation_map dvd rel).2.2.1
  rw [Gamma0_mem, Gamma0_mem, e]
  exact (ZMod.unitsMap dvd d).mul_right_eq_zero

theorem det_relation_principal {N M : ℕ} (dvd : M ∣ N) {d : (ZMod N)ˣ} {g h : SL(2,ℤ)}
    (rel : determinantConjugate d g h) : g ∈ Gamma M ↔ h ∈ Gamma M := by
  obtain ⟨aa, bb, cc, dd⟩ := det_relation_map dvd rel
  rw [Gamma_mem, Gamma_mem, aa, ← bb, cc, dd, Units.mul_right_eq_zero, Units.mul_right_eq_zero]

theorem exists_backward_level_lift {N M : ℕ} (np : 0 < N) (dvd : M ∣ N)
    (d : (ZMod N)ˣ) (h : Gamma0 M) : ∃ g : Gamma0 M, determinantConjugate d g.val h.val := by
  obtain ⟨g, eqn⟩ := exists_determinant_lift np.ne' d⁻¹ h.val
  exact ⟨⟨g, (det_relation_gamma_zero dvd eqn).mp h.property⟩, det_relation_reverse eqn⟩

private theorem fourth_power_action (σ : GalQ) (a : ℂˣ) (ha : a^4 = 1) :
    complexLift σ (a : ℂ) = (a : ℂ)^((levelDeterminant 4 σ).val.val) := by
  let z := RationalTranslation.phase_primitive (r := 4) (by decide)
  have h := modularCyclotomicCharacter.spec ℂ z.card_rootsOfUnity (complexLift σ).toRingEquiv
    ((mem_rootsOfUnity' 4 a).mpr (congrArg Units.val ha))
  rw [levelDeterminant_complex]
  exact h.trans (by rw [← z.autToPow_eq_modularCyclotomicCharacter 4 ℚ (complexLift σ)]; rfl)

/-- The normalized eta character on the complementary factor obeys the full coefficient
reciprocity law at every principal level divisible by four. -/
theorem eta_six_determinant_galois {n : ℕ+} (four : 4 ∣ (n : ℕ)) (σ : GalQ)
    {g h : SL(2,ℤ)} (rel : determinantConjugate (levelDeterminant n σ) g h) :
    complexLift σ (etaSixCharacter g : ℂ) = (etaSixCharacter h : ℂ) := by
  let t : (ZMod 4)ˣ := levelDeterminant 4 σ
  have four' : ((4 : ℕ+) : ℕ) ∣ (n : ℕ) := four
  have E := det_relation_map four' rel
  rw [levelDeterminant_compatible (n := 4) four' σ] at E
  change determinantConjugate t g h at E
  have c : (h 1 0 : ZMod 4) = (t⁻¹).val * (g 1 0 : ZMod 4) := by
    rw [E.2.2.1, ← mul_assoc]
    rw [show (t⁻¹).val * t.val = (1 : ZMod 4) from t.inv_mul, one_mul]
  have ex := quartic_determinant_twist t E.1.symm E.2.1.symm c E.2.2.2.symm
  have i4 : Complex.I^4 = 1 := by rw [show 4=2*2 by decide, pow_mul, Complex.I_sq]; norm_num
  rw [fourth_power_action σ _ (etaSixCharacter_four g)]
  change (Complex.I^(quarticExponent g).val)^t.val.val = Complex.I^(quarticExponent h).val
  rw [ex, ZMod.val_mul, ← pow_eq_pow_mod _ i4, ← pow_mul, Nat.mul_comm]

end OggCES.J0.DyadicCohomology

