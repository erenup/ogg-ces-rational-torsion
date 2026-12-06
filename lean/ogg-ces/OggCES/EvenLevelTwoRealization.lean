import OggCES.EvenCharacterTools
import OggCES.QuadraticJacobiConductor

/-! # Realization of two-primary characters at levels `2M`, `M` odd

Paper, Lemmas class2M and real2M: a two-primary congruence character of `Γ₀(2M)` that is
compatible with complex conjugation and trivial on `-1` is `sgnᵇ` times the multiplier
of a weight-zero eta cube `(η(z)/η(2z))^{3a} (η(z)/η(dz))³`, `d ∣ M`.

The proof matches the values at `T` and at `L = (1 0; 2M 1)` using `θ₂` and `ψ₂`
(the relation `(χ(L)χ(T)^{-M})⁴ = 1` makes this possible), so the remaining factor
is a Dirichlet character of `d`, which is quadratic by the reflection. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits DyadicCohomology
open scoped MatrixGroups

private theorem unit_powers {n : ℕ} [NeZero n] {x y : ℂˣ}
    (prim : IsPrimitiveRoot x n) (hy : y^n = 1) : ∃ i < n, x^i = y := by
  have root : (y : ℂ)^n = 1 := by rw [← Units.val_pow_eq_pow_val, hy]; rfl
  obtain ⟨i, hi, e⟩ := (IsPrimitiveRoot.coe_units_iff.mpr prim).eq_pow_of_pow_eq_one root
  exact ⟨i, hi, Units.ext (by simpa using e)⟩

theorem gammaAtDivisor_translation {N d : ℕ} (h : d ∣ N) :
    gammaAtDivisor h (translation N) = translation d := rfl

theorem gammaAtDivisor_lower_two (M : ℕ) :
    gammaAtDivisor (dvd_mul_right 2 M) (lowerGenerator (2*M)) = (lowerGenerator 2)^M :=
  Subtype.ext (lower_multiple 2 M)

theorem lowerGenerator_two : lowerGenerator 2 = ellipticTwo * translation 2 := by
  simp [ellipticTwo]

theorem quarticAt_lower_two (M : ℕ) (oddM : Odd M) : quarticAt (2*M) (lowerGenerator (2*M)) = -1 := by
  have e : ((lowerGenerator (2*M) : Gamma0 (2*M)) : SL(2,ℤ)) = ((lowerGenerator 2 ^ M : Gamma0 2) : SL(2,ℤ)) :=
    lower_multiple 2 M
  change etaSixCharacter ((lowerGenerator (2*M) : Gamma0 (2*M)) : SL(2,ℤ)) = -1
  rw [e, Subgroup.coe_pow, map_pow]
  have h : etaSixCharacter (lowerGenerator 2 : SL(2,ℤ)) = -1 := by
    apply Units.ext
    change (levelTwoQuartic (lowerGenerator 2) : ℂ) = -1
    rw [lowerGenerator_two, map_mul, Units.val_mul, levelTwo_quartic_elliptic, levelTwo_quartic_translation,
      Complex.I_mul_I]
  rw [h, oddM.neg_one_pow]

theorem quarticAt_translation (N : ℕ) : (quarticAt N (translation N) : ℂ) = Complex.I :=
  levelTwo_quartic_translation

/-- `diagonalUnit` commutes with passing to a divisor of the level. -/
theorem diagonalUnit_divisor {N d : ℕ} [NeZero N] [NeZero d] (h : d ∣ N) (g : Gamma0 N) :
    ZMod.unitsMap h (diagonalUnit N g) = diagonalUnit d (gammaAtDivisor h g) := by
  apply Units.ext
  change ZMod.castHom h (ZMod d) ((g.val 1 1 : ℤ) : ZMod N) = (g.val 1 1 : ZMod d)
  rw [map_intCast]

private theorem units_bijective (M : ℕ) [NeZero M] (oddM : Odd M) :
    Function.Bijective (ZMod.unitsMap (dvd_mul_left M 2) : (ZMod (2*M))ˣ →* (ZMod M)ˣ) := by
  have : NeZero (2*M) := ⟨by have := NeZero.ne M; omega⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨ZMod.unitsMap_surjective _, ?_⟩
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_mul (Nat.coprime_two_left.mpr oddM), Nat.totient_two, one_mul]

/-- Paper, Lemmas class2M and real2M. -/
theorem levelTwoOdd_realization {M m k : ℕ} (Mp : 0 < M) (oddM : Odd M) (mp : 0 < m)
    (χ : Gamma0 (2*M) →* ℂˣ) (per : CongruenceAt m χ) (kill : ∀ g, χ g ^ (2^k) = 1)
    (refl : χ.comp (reflectGammaZero (2*M)) = χ⁻¹) (central : χ (negativeId (2*M)) = 1) :
    ∃ (b : ℕ) (c : ℕ → ℤ) (w : ∑ d ∈ (2*M).divisors, c d = 0), b ≤ 1 ∧
      ∀ g, χ g = (signCharacter ℂ g.val)^b * etaChar c w g := by
  have np : 0 < 2*M := by omega
  have two : 2 ∣ 2*M := dvd_mul_right 2 M
  have w2 := pair_weight np two
  let θ := etaChar (pair 1 2) w2
  let ψ := quarticAt (2*M)
  let T := translation (2*M)
  let L := lowerGenerator (2*M)
  let ζ : ℂˣ := levelTwoEtaCharacter (translation 2)
  have prim : IsPrimitiveRoot ζ 8 := IsPrimitiveRoot.coe_units_iff.mp levelTwo_eta_translation_primitive
  have θT : θ T = ζ := etaTwistMultiplier_pair_two np two w2 T
  have θL : θ L = ζ^M := by
    change (etaTwistMultiplier (pair 1 2) w2 L : ℂˣ) = _
    rw [etaTwistMultiplier_pair_two np two w2 L, gammaAtDivisor_lower_two, map_pow, lowerGenerator_two,
      map_mul, levelTwo_eta_elliptic, one_mul]
  have ψT : ψ T ^ 8 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, quarticAt_translation]
    simp [show (8:ℕ) = 4*2 from rfl, pow_mul, Complex.I_pow_four]
  have ψL : ψ L = -1 := quarticAt_lower_two M oddM
  obtain ⟨eT, eL⟩ := parabolic_eighth np mp χ per kill
  have rel := level_two_odd_relation Mp oddM mp χ per kill
  obtain ⟨α, _, hα⟩ := unit_powers prim eT
  obtain ⟨s, _, hs⟩ := unit_powers prim ψT
  -- `ξ` kills `T` and has a primitive fourth root of unity at `L`.
  let ξ := ψ * (θ^s)⁻¹
  have ξT : ξ T = 1 := by
    change ψ T * (θ T ^ s)⁻¹ = 1
    rw [θT, hs, mul_inv_cancel]
  have Isq : (ψ T)^2 = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, quarticAt_translation, Complex.I_sq]
    rfl
  have h2s : ζ^(s*2) = -1 := by rw [pow_mul, hs, Isq]
  have key : (θ L ^ s)^2 = -1 := by
    rw [θL, ← pow_mul, ← pow_mul, show M * (s * 2) = s * 2 * M by ring, pow_mul, h2s, oddM.neg_one_pow]
  have ξL : (ξ L)^2 = -1 := by
    change (ψ L * (θ L ^ s)⁻¹)^2 = -1
    rw [mul_pow, inv_pow, key, ψL, neg_one_sq, one_mul, inv_neg_one]
  have ξprim : IsPrimitiveRoot (ξ L) 4 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by decide) ?_ ?_
    · rw [show (4:ℕ) = 2*2 from rfl, pow_mul, ξL, neg_one_sq]
    · intro l lp l4 hl
      interval_cases l
      · simp at hl
        have : (ξ L)^2 = 1 := by rw [hl, one_pow]
        rw [ξL] at this
        exact absurd (congrArg Units.val this) (by norm_num)
      · rw [ξL] at hl
        exact absurd (congrArg Units.val hl) (by norm_num)
      · have h4 : (ξ L)^4 = 1 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, ξL, neg_one_sq]
        have : ξ L = 1 := by
          have e := congrArg (· * ξ L) hl
          simp only [← pow_succ] at e
          rw [h4, one_mul] at e
          exact e.symm
        rw [this, one_pow] at ξL
        exact absurd (congrArg Units.val ξL) (by norm_num)
  let χ₁ := χ * (θ^α)⁻¹
  have χ₁T : χ₁ T = 1 := by
    change χ T * (θ T ^ α)⁻¹ = 1
    rw [θT, hα, mul_inv_cancel]
  have χ₁L : (χ₁ L)^4 = 1 := by
    change (χ L * (θ L ^ α)⁻¹)^4 = 1
    rw [θL, ← pow_mul, mul_comm M α, pow_mul, hα]
    exact rel
  obtain ⟨j, _, hj⟩ := unit_powers ξprim χ₁L
  let χ₂ := χ₁ * (ξ^j)⁻¹
  have χ₂T : χ₂ T = 1 := by
    change χ₁ T * ((ξ T)^j)⁻¹ = 1
    rw [χ₁T, ξT, one_pow, inv_one, one_mul]
  have χ₂L : χ₂ L = 1 := by
    change χ₁ L * ((ξ L)^j)⁻¹ = 1
    rw [hj, mul_inv_cancel]
  obtain ⟨mθ, mθp, perθ⟩ := etaChar_congruence np (pair 1 2) w2
  have mm : 0 < m*mθ*4 := by positivity
  have per₂ : CongruenceAt (m*mθ*4) χ₂ := by
    have cχ : CongruenceAt (m*mθ*4) χ := congruence_mono per ⟨mθ*4, by ring⟩
    have cθ : CongruenceAt (m*mθ*4) θ := congruence_mono perθ ⟨m*4, by ring⟩
    have cψ : CongruenceAt (m*mθ*4) ψ := congruence_mono (quarticAt_congruence _) ⟨m*mθ, by ring⟩
    exact congruence_mul (congruence_mul cχ (congruence_inv (congruence_pow cθ α)))
      (congruence_inv (congruence_pow (congruence_mul cψ (congruence_inv (congruence_pow cθ s))) j))
  obtain ⟨φ, hφ⟩ := character_of_trivial_parabolics np mm χ₂ per₂ χ₂T χ₂L
  -- reflection: `φ` is quadratic
  have reflθ := etaChar_reflect np (pair 1 2) w2
  have reflψ := quarticAt_reflect (2*M)
  have refl₂ (g : Gamma0 (2*M)) : χ₂ (reflectGammaZero (2*M) g) = (χ₂ g)⁻¹ := by
    have a := DFunLike.congr_fun refl g
    have b := DFunLike.congr_fun reflθ g
    have c := DFunLike.congr_fun reflψ g
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply] at a b c
    change χ _ * (θ _ ^ α)⁻¹ * ((ψ _ * (θ _ ^ s)⁻¹)^j)⁻¹ = (χ g * (θ g ^ α)⁻¹ * ((ψ g * (θ g ^ s)⁻¹)^j)⁻¹)⁻¹
    rw [a, b, c]
    simp only [mul_inv, inv_pow, inv_inv, mul_pow]
    rfl
  have sq (u : (ZMod (2*M))ˣ) : (φ u)^2 = 1 := by
    obtain ⟨g, rfl⟩ := diagonalUnit_surjective np u
    have diag : diagonalUnit (2*M) (reflectGammaZero (2*M) g) = diagonalUnit (2*M) g := Units.ext rfl
    have e := refl₂ g
    rw [← hφ, MonoidHom.comp_apply, MonoidHom.comp_apply, diag] at e
    rw [pow_two]
    nth_rewrite 2 [e]
    exact mul_inv_cancel _
  -- transfer `φ` to `(ZMod M)ˣ` and write it as a Jacobi symbol
  have : NeZero M := ⟨Mp.ne'⟩
  have : NeZero (2*M) := ⟨np.ne'⟩
  let e := MulEquiv.ofBijective _ (units_bijective M oddM)
  let φ' : (ZMod M)ˣ →* ℂˣ := φ.comp e.symm.toMonoidHom
  have sq' (u : (ZMod M)ˣ) : (φ' u)^2 = 1 := sq _
  obtain ⟨d, hd, hφ'⟩ := quadratic_character_jacobi_divisor Mp oddM φ' sq'
  have : NeZero (d:ℕ) := ⟨d.property.ne'⟩
  have d2M : (d:ℕ) ∣ 2*M := hd.trans (dvd_mul_left M 2)
  have χ₂jac (g : Gamma0 (2*M)) :
      χ₂ g = jacobiUnits d ℂ (diagonalUnit d (gammaAtDivisor d2M g)) := by
    have h1 : χ₂ g = φ (diagonalUnit (2*M) g) := (DFunLike.congr_fun hφ g).symm
    have h2 : φ (diagonalUnit (2*M) g) = φ' (ZMod.unitsMap (dvd_mul_left M 2) (diagonalUnit (2*M) g)) := by
      change φ _ = φ (e.symm (e _))
      rw [MulEquiv.symm_apply_apply]
    rw [h1, h2, hφ', MonoidHom.comp_apply, ← MonoidHom.comp_apply (ZMod.unitsMap hd), ZMod.unitsMap_comp,
      diagonalUnit_divisor]
  -- the Dirichlet factor is the multiplier of `(η(z)/η(dz))³` up to a power of `ψ₂`
  let cd : ℕ → ℤ := if (d:ℕ) = 1 then 0 else pair 1 d
  have wd : ∑ x ∈ (2*M).divisors, cd x = 0 := by
    by_cases h1 : (d:ℕ) = 1
    · simp [cd, h1]
    · simpa [cd, h1] using pair_weight np d2M
  have hχ₂ (g : Gamma0 (2*M)) : χ₂ g = etaChar cd wd g * (ψ g)^(((d:ℕ)-1)/2) := by
    rw [χ₂jac g]
    by_cases h1 : (d:ℕ) = 1
    · have e1 : etaChar cd wd g = 1 := by
        rw [etaChar_apply]
        apply etaTwistMultiplier_eq_of_transform _ _ g 1 ⟨Complex.I, by simp⟩
        simp [cd, h1, etaTwist, etaProduct]
      have sub : Subsingleton (ZMod (d:ℕ))ˣ := by
        rw [h1]; infer_instance
      rw [e1, Subsingleton.elim (diagonalUnit (d:ℕ) (gammaAtDivisor d2M g)) 1, map_one,
        show ((d:ℕ)-1)/2 = 0 by omega, pow_zero, one_mul]
    · have od : Odd (d:ℕ) := oddM.of_dvd_nat hd
      have e1 : etaChar cd wd g = etaCubeJacobiCharacter d (gammaAtDivisor d2M g) := by
        rw [etaChar_apply]
        have := etaTwistMultiplier_pair_odd np d2M od h1 (by simpa [cd, h1] using wd) g
        simpa [cd, h1] using this
      rw [e1]
      change _ = (etaSixCharacter.comp (Gamma0 (d:ℕ)).subtype ^ ((1 - ((d:ℕ):ℤ)) / 2) *
        (jacobiUnits d ℂ).comp (diagonalUnit d)) (gammaAtDivisor d2M g) * _
      rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply]
      have ex : (1 - ((d:ℕ):ℤ)) / 2 = -((((d:ℕ)-1)/2 : ℕ) : ℤ) := by
        obtain ⟨t, ht⟩ := od
        rw [ht]
        push_cast
        omega
      rw [ex, _root_.zpow_neg, zpow_natCast]
      change _ = (etaSixCharacter g.val ^ (((d:ℕ)-1)/2))⁻¹ * _ * etaSixCharacter g.val ^ (((d:ℕ)-1)/2)
      rw [mul_comm (etaSixCharacter g.val ^ (((d:ℕ)-1)/2))⁻¹, _root_.inv_mul_cancel_right]
  -- collect the exponents
  have θ8 (g : Gamma0 (2*M)) : (θ g)^8 = 1 := etaChar_eighth _ _ g
  have inv7 (g : Gamma0 (2*M)) : (θ g ^ s)⁻¹ = θ g ^ (7*s) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, show s + 7*s = 8*s by ring, pow_mul, θ8, one_pow]
  have hmain (g : Gamma0 (2*M)) :
      χ g = etaChar cd wd g * (θ g)^(α + 7*s*j) * (ψ g)^(((d:ℕ)-1)/2 + j) := by
    have def₂ : χ₂ g = χ g * (θ g ^ α)⁻¹ * ((ψ g * (θ g ^ s)⁻¹)^j)⁻¹ := rfl
    have e := def₂.symm.trans (hχ₂ g)
    rw [inv7] at e
    have e' : χ g = etaChar cd wd g * (ψ g)^(((d:ℕ)-1)/2) * θ g ^ α * (ψ g * θ g ^ (7*s))^j := by
      rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul] at e
      rw [e, mul_right_comm]
    rw [e']
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow]
    ring
  -- the power of `ψ₂` is even since everything is trivial on `-1`
  have J2 : Even (((d:ℕ)-1)/2 + j) := by
    have e := hmain (negativeId (2*M))
    rw [central, etaChar_negative, one_mul] at e
    change 1 = θ (negativeId (2*M)) ^ _ * quarticAt (2*M) (negativeId (2*M)) ^ _ at e
    rw [show θ (negativeId (2*M)) = 1 from etaChar_negative _ _, one_pow, one_mul,
      quarticAt_negative] at e
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at e
    exact absurd (congrArg Units.val e) (by norm_num)
  obtain ⟨K, hK⟩ := J2
  have wA : ∑ x ∈ (2*M).divisors, ((α + 7*s*j) • pair 1 2) x = 0 := by
    simp only [Pi.smul_apply]
    rw [← Finset.smul_sum, w2, smul_zero]
  refine ⟨K % 2, (α + 7*s*j) • pair 1 2 + cd, twistWeight_add wA wd, by omega, ?_⟩
  intro g
  have sgn2 : (signCharacter ℂ g.val)^2 = 1 := by
    rw [← quarticAt_sq, ← pow_mul]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    change (Complex.I^(quarticExponent g.val).val)^(2*2) = 1
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  have sgnK : (signCharacter ℂ g.val)^K = (signCharacter ℂ g.val)^(K % 2) := by
    conv_lhs => rw [← Nat.mod_add_div K 2]
    rw [pow_add, pow_mul, sgn2, one_pow, mul_one]
  have hψ : (ψ g)^(((d:ℕ)-1)/2 + j) = (signCharacter ℂ g.val)^(K % 2) := by
    rw [hK, ← two_mul, pow_mul, quarticAt_sq, sgnK]
  have hθ : (etaTwistMultiplier ((α + 7*s*j) • pair 1 2 + cd) (twistWeight_add wA wd) g : ℂˣ) =
      etaChar cd wd g * (θ g)^(α + 7*s*j) := by
    rw [etaTwistMultiplier_add _ _ wA wd, etaTwistMultiplier_nsmul _ w2 _ wA, mul_comm]
    rfl
  rw [hmain g, hψ, show etaChar ((α + 7*s*j) • pair 1 2 + cd) (twistWeight_add wA wd) g =
    etaChar cd wd g * (θ g)^(α + 7*s*j) from hθ, mul_comm (signCharacter ℂ g.val ^ (K % 2))]

end OggCES.J0.DyadicCharacter
