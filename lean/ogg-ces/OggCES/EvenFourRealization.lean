import OggCES.EvenFourCharacters
import OggCES.QuadraticJacobiConductor

/-! # Realization of two-primary characters at levels divisible by four

Paper, Lemmas char2a and class4: a two-primary congruence character of `Γ₀(N)`, `4 ∣ N`,
compatible with complex conjugation and trivial on `-1`, is the multiplier of a weight-zero
eta cube. No sign factor is needed.

The values at `T` and `L = (1 0; N 1)` are matched with `θ₁ = (η(z)/η(2z))³` and
`θ_{N/2} = (η(Nz/2)/η(Nz))³` (the matrix `(1 h; h 1)`, `h = N/2` even, is invertible modulo
eight). The remaining character is a quadratic Dirichlet character `φ` of `d`, even since it
is trivial on `-1`. Its odd part is a Jacobi symbol, which is the multiplier of
`(η(z)/η(Dz))³` up to a power of `ψ₂ = φ₄(d) θ`; the remaining even quadratic character of
`(ℤ/2ᵃ)ˣ` is trivial or `ϕ₈`, the multiplier of `v₈`. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Matrix ModularGroup CongruenceSubgroup CubicCharacter CongruenceFourier TernaryUnits UpperHalfPlane
  DyadicCohomology
open scoped MatrixGroups

/-! ### Squares modulo powers of two -/

theorem two_adic_square_int : ∀ k : ℕ, ∀ u : ℤ, u % 8 = 1 → ∃ x : ℤ, (2:ℤ)^(k+3) ∣ x^2 - u := by
  intro k
  induction k with
  | zero =>
    intro u hu
    exact ⟨1, ⟨(1 - u)/8, by omega⟩⟩
  | succ k ih =>
    intro u hu
    obtain ⟨x, t, ht⟩ := ih u hu
    have xodd : x % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one x with h | h
      · exfalso
        obtain ⟨s, hs⟩ : ∃ s, x = 2*s := ⟨x/2, by omega⟩
        have e : u = 4*(s^2) - 8*(2^k*t) := by
          rw [hs] at ht
          linear_combination -ht
        generalize s^2 = A at e
        generalize 2^k*t = B at e
        omega
      · exact h
    obtain ⟨s, hs⟩ : ∃ s, x = 2*s + 1 := ⟨x/2, by omega⟩
    refine ⟨x + 2^(k+2)*t, t*(s+1) + 2^k*t^2, ?_⟩
    rw [show k + 1 + 3 = k + 4 by ring]
    linear_combination ht + 2^(k+3)*t*hs

theorem two_adic_square {a : ℕ} (ha : 3 ≤ a) (h8 : 8 ∣ 2^a) (u : (ZMod (2^a))ˣ)
    (hu : ZMod.unitsMap h8 u = 1) : ∃ v : (ZMod (2^a))ˣ, v^2 = u := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  let U : ℤ := ((u : ZMod (2^(k+3))).val : ℤ)
  have castU : ((U : ℤ) : ZMod (2^(k+3))) = (u : ZMod (2^(k+3))) := by
    simp [U, ZMod.natCast_zmod_val]
  have hU : U % 8 = 1 := by
    have e : ((U : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := by
      have := congrArg Units.val hu
      change ZMod.castHom h8 (ZMod 8) (u : ZMod (2^(k+3))) = 1 at this
      rw [← castU, map_intCast] at this
      rw [this, Int.cast_one]
    have := (ZMod.intCast_eq_intCast_iff' U 1 8).mp e
    simpa using this
  obtain ⟨x, hx⟩ := two_adic_square_int k U hU
  have sqx : ((x : ZMod (2^(k+3))))^2 = (u : ZMod (2^(k+3))) := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2 - U) (2^(k+3))).mpr (by exact_mod_cast hx)
    push_cast at z
    rw [sub_eq_zero] at z
    rw [z, castU]
  have unit : IsUnit (x : ZMod (2^(k+3))) := by
    have h := u.isUnit
    rw [← sqx, pow_two] at h
    exact isUnit_of_mul_isUnit_left h
  exact ⟨unit.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, sqx])⟩

/-! ### Even quadratic characters of `(ℤ/2ᵃ)ˣ` -/

theorem units_eight_cases : ∀ u : (ZMod 8)ˣ, u = 1 ∨ u = fiveEight ∨ u = -1 ∨ u = -1 * fiveEight := by
  decide

theorem char_eight_ext {ψ ψ' : (ZMod 8)ˣ →* ℂˣ} (h5 : ψ fiveEight = ψ' fiveEight) (h7 : ψ (-1) = ψ' (-1)) :
    ψ = ψ' := by
  ext1 u
  rcases units_eight_cases u with rfl | rfl | rfl | rfl
  · simp
  · exact h5
  · exact h7
  · rw [map_mul, map_mul, h5, h7]

theorem units_sq_eq_one {x : ℂˣ} (h : x^2 = 1) : x = 1 ∨ x = -1 := by
  have h' : (x : ℂ) * x = 1 := by rw [← pow_two, ← Units.val_pow_eq_pow_val, h, Units.val_one]
  rcases mul_self_eq_one_iff.mp h' with e | e
  · exact Or.inl (Units.ext e)
  · exact Or.inr (Units.ext (by rw [e, Units.val_neg, Units.val_one]))

theorem units_four_cases : ∀ u : (ZMod (2^2))ˣ, u = 1 ∨ u = -1 := by decide

/-- An even quadratic character of `(ℤ/2ᵃ)ˣ`, `a ≥ 2`, is trivial or the pullback of `ϕ₈`. -/
theorem even_quadratic_two_power {a : ℕ} (ha : 2 ≤ a) (ϕ : (ZMod 8)ˣ →* ℂˣ) (ϕ5 : ϕ fiveEight = -1)
    (ϕ7 : ϕ (-1) = 1) (φ : (ZMod (2^a))ˣ →* ℂˣ) (sq : ∀ u, φ u ^ 2 = 1) (ev : φ (-1) = 1) :
    φ = 1 ∨ ∃ h8 : 8 ∣ 2^a, φ = ϕ.comp (ZMod.unitsMap h8) := by
  rcases Nat.lt_or_ge a 3 with h2 | h3
  · obtain rfl : a = 2 := by omega
    left
    ext1 u
    rcases units_four_cases u with rfl | rfl
    · simp
    · simp [ev]
  · have h8 : 8 ∣ 2^a := (pow_dvd_pow 2 h3 : 2^3 ∣ 2^a)
    let f : (ZMod (2^a))ˣ →* (ZMod 8)ˣ := ZMod.unitsMap h8
    have onto : Function.Surjective f := ZMod.unitsMap_surjective h8
    have kernel : f.ker ≤ φ.ker := by
      intro u hu
      obtain ⟨v, rfl⟩ := two_adic_square h3 h8 u (MonoidHom.mem_ker.mp hu)
      rw [MonoidHom.mem_ker, map_pow, sq]
    let ψ := f.liftOfRightInverse (Function.surjInv onto) (Function.surjInv_eq onto) ⟨φ, kernel⟩
    have hψ : ψ.comp f = φ := f.liftOfRightInverse_comp _ _ ⟨φ, kernel⟩
    have val (u : (ZMod (2^a))ˣ) : ψ (f u) = φ u := DFunLike.congr_fun hψ u
    have neg : f (-1) = -1 := Units.ext (by
      change ZMod.castHom h8 (ZMod 8) (((-1 : (ZMod (2^a))ˣ) : ZMod (2^a))) = ((-1 : (ZMod 8)ˣ) : ZMod 8)
      rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one])
    have ψ7 : ψ (-1) = 1 := by rw [← neg, val, ev]
    obtain ⟨u5, hu5⟩ := onto fiveEight
    have ψsq : ψ fiveEight ^ 2 = 1 := by rw [← hu5, val, sq]
    rcases units_sq_eq_one ψsq with h | h
    · left
      have : ψ = 1 := char_eight_ext (by rw [h]; rfl) (by rw [ψ7]; rfl)
      rw [← hψ, this]
      rfl
    · right
      refine ⟨h8, ?_⟩
      have : ψ = ϕ := char_eight_ext (by rw [h, ϕ5]) (by rw [ψ7, ϕ7])
      rw [← hψ, this]


/-! ### Quadratic Dirichlet characters of `d` -/

theorem etaChar_zero {N : ℕ} (w : ∑ d ∈ N.divisors, (0 : ℕ → ℤ) d = 0) (g : Gamma0 N) : etaChar 0 w g = 1 := by
  rw [etaChar_apply]
  apply etaTwistMultiplier_eq_of_transform _ _ g 1 ⟨Complex.I, by simp⟩
  simp [etaTwist, etaProduct]

theorem unitsMap_neg_one {m n : ℕ} (h : n ∣ m) : ZMod.unitsMap h (-1 : (ZMod m)ˣ) = -1 :=
  Units.ext (by
    change ZMod.castHom h (ZMod n) (((-1 : (ZMod m)ˣ) : ZMod m)) = ((-1 : (ZMod n)ˣ) : ZMod n)
    rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one])

theorem diagonalUnit_chain {N d e : ℕ} [NeZero N] [NeZero d] [NeZero e] (dN : d ∣ N) (ed : e ∣ d)
    (g : Gamma0 N) :
    ZMod.unitsMap ed (ZMod.unitsMap dN (diagonalUnit N g)) = diagonalUnit e (gammaAtDivisor (ed.trans dN) g) := by
  rw [← MonoidHom.comp_apply (ZMod.unitsMap ed), ZMod.unitsMap_comp, diagonalUnit_divisor]

/-- A quadratic character of `d` modulo `N`, `4 ∣ N`, trivial on `-1`, is an eta multiplier. -/
theorem dirichlet_realization_four {N : ℕ} (np : 0 < N) (four : 4 ∣ N) (φ : (ZMod N)ˣ →* ℂˣ)
    (sq : ∀ u, φ u ^ 2 = 1) (ev : φ (-1) = 1) :
    ∃ (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0), ∀ g, φ (diagonalUnit N g) = etaChar c w g := by
  obtain ⟨a, M, oddM, rfl⟩ := Nat.exists_eq_two_pow_mul_odd np.ne'
  have Mp : 0 < M := oddM.pos
  have cop : Nat.Coprime (2^a) M := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr oddM)
  have h4 : 4 ∣ 2^a := (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr oddM)).dvd_of_dvd_mul_right four
  have ha : 2 ≤ a := by
    by_contra h
    push Not at h
    interval_cases a <;> simp_all
  have : NeZero (2^a * M) := ⟨np.ne'⟩
  have : NeZero (2^a) := ⟨by positivity⟩
  have : NeZero M := ⟨Mp.ne'⟩
  have : NeZero 4 := ⟨by decide⟩
  have : NeZero 8 := ⟨by decide⟩
  have d2 : 2^a ∣ 2^a * M := dvd_mul_right _ _
  have dM : M ∣ 2^a * M := dvd_mul_left _ _
  let e : (ZMod (2^a * M))ˣ ≃* (ZMod (2^a))ˣ × (ZMod M)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits
  have e1 (u : (ZMod (2^a * M))ˣ) : (e u).1 = ZMod.unitsMap d2 u := Units.ext (by
    change ((ZMod.chineseRemainder cop) (u : ZMod (2^a * M))).1 = ZMod.castHom d2 (ZMod (2^a)) (u : ZMod (2^a * M))
    rw [ZMod.castHom_apply]
    exact Prod.fst_zmod_cast _)
  have e2 (u : (ZMod (2^a * M))ˣ) : (e u).2 = ZMod.unitsMap dM u := Units.ext (by
    change ((ZMod.chineseRemainder cop) (u : ZMod (2^a * M))).2 = ZMod.castHom dM (ZMod M) (u : ZMod (2^a * M))
    rw [ZMod.castHom_apply]
    exact Prod.snd_zmod_cast _)
  let φ2 : (ZMod (2^a))ˣ →* ℂˣ := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inl _ _))
  let φo : (ZMod M)ˣ →* ℂˣ := φ.comp (e.symm.toMonoidHom.comp (MonoidHom.inr _ _))
  have split (u : (ZMod (2^a * M))ˣ) : φ u = φ2 (ZMod.unitsMap d2 u) * φo (ZMod.unitsMap dM u) := by
    rw [← e1, ← e2]
    change φ u = φ (e.symm ((e u).1, 1)) * φ (e.symm (1, (e u).2))
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, MulEquiv.symm_apply_apply]
  obtain ⟨D, hD, hφo⟩ := quadratic_character_jacobi_divisor Mp oddM φo (fun u ↦ sq _)
  have : NeZero (D:ℕ) := ⟨D.property.ne'⟩
  have DN : (D:ℕ) ∣ 2^a * M := hD.trans dM
  obtain ⟨φ4, φ4neg, hφ4⟩ := quartic_four
  have φ4sq (u : (ZMod 4)ˣ) : φ4 u ^ 2 = 1 := by
    rcases (by decide : ∀ v : (ZMod 4)ˣ, v = 1 ∨ v = -1) u with rfl | rfl
    · simp
    · rw [φ4neg]; simp
  -- the odd part through a Jacobi symbol
  have jac (g : Gamma0 (2^a * M)) :
      φo (ZMod.unitsMap dM (diagonalUnit _ g)) = jacobiUnits D ℂ (diagonalUnit D (gammaAtDivisor DN g)) := by
    rw [hφo, MonoidHom.comp_apply, diagonalUnit_chain dM hD]
  let k := ((D:ℕ) - 1) / 2
  let φ2' : (ZMod (2^a))ˣ →* ℂˣ := φ2 * (φ4.comp (ZMod.unitsMap h4))^k
  let cD : ℕ → ℤ := if (D:ℕ) = 1 then 0 else pair 1 D + k • cFour
  have wD : ∑ x ∈ (2^a * M).divisors, cD x = 0 := by
    by_cases h1 : (D:ℕ) = 1
    · simp [cD, h1]
    · simp only [cD, h1, if_false]
      exact weight_add (pair_weight np DN) (weight_nsmul (cFour_weight np four) k)
  have main (g : Gamma0 (2^a * M)) :
      φ (diagonalUnit _ g) = φ2' (ZMod.unitsMap d2 (diagonalUnit _ g)) * etaChar cD wD g := by
    rw [split, jac]
    by_cases h1 : (D:ℕ) = 1
    · have sub : Subsingleton (ZMod (D:ℕ))ˣ := by rw [h1]; infer_instance
      have k0 : k = 0 := by simp [k, h1]
      rw [Subsingleton.elim (diagonalUnit (D:ℕ) (gammaAtDivisor DN g)) 1, map_one, mul_one,
        etaChar_congr (show cD = 0 by simp [cD, h1]) wD (by simp), etaChar_zero, mul_one]
      simp [φ2', k0]
    · have od : Odd (D:ℕ) := oddM.of_dvd_nat hD
      have hcD : cD = pair 1 D + k • cFour := by simp [cD, h1]
      have wP := pair_weight np DN
      have wC := cFour_weight np four
      have e1' : etaChar (pair 1 D) wP g = etaCubeJacobiCharacter D (gammaAtDivisor DN g) := by
        rw [etaChar_apply]
        exact etaTwistMultiplier_pair_odd np DN od h1 wP g
      have jacobi : jacobiUnits D ℂ (diagonalUnit D (gammaAtDivisor DN g)) =
          etaChar (pair 1 D) wP g * (quarticAt _ g)^k := by
        rw [e1']
        change _ = (etaSixCharacter.comp (Gamma0 (D:ℕ)).subtype ^ ((1 - ((D:ℕ):ℤ)) / 2) *
          (jacobiUnits D ℂ).comp (diagonalUnit D)) (gammaAtDivisor DN g) * _
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.zpow_apply, MonoidHom.comp_apply]
        have ex : (1 - ((D:ℕ):ℤ)) / 2 = -((k : ℕ) : ℤ) := by
          obtain ⟨t, ht⟩ := od
          simp only [k, ht]
          push_cast
          omega
        rw [ex, _root_.zpow_neg, zpow_natCast]
        change _ = (etaSixCharacter g.val ^ k)⁻¹ * _ * etaSixCharacter g.val ^ k
        rw [mul_comm (etaSixCharacter g.val ^ k)⁻¹, _root_.inv_mul_cancel_right]
      have quart : quarticAt _ g = φ4 (ZMod.unitsMap h4 (ZMod.unitsMap d2 (diagonalUnit _ g))) *
          etaChar cFour wC g := by
        rw [quarticAt_restrict four, hφ4, diagonalUnit_chain d2 h4,
          etaChar_restrict np four cFour cFour_support (cFour_weight (by decide) dvd_rfl) wC g]
      rw [jacobi, quart, etaChar_congr hcD wD (weight_add wP (weight_nsmul wC k)),
        etaChar_add wP (weight_nsmul wC k), etaChar_nsmul wC]
      simp only [φ2', MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply]
      rw [mul_pow]
      apply Units.ext
      simp only [Units.val_mul]
      ring
  -- `φ2'` is an even quadratic character
  have sq2' (u : (ZMod (2^a))ˣ) : φ2' u ^ 2 = 1 := by
    simp only [φ2', MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, φ4sq, one_pow, mul_one]
    exact sq _
  have ev2' : φ2' (-1) = 1 := by
    have m := main (negativeId _)
    rw [diagonalUnit_negative, ev, etaChar_negative, mul_one, unitsMap_neg_one] at m
    exact m.symm
  obtain ⟨ϕ, ϕ5, ϕ7, _, hϕ⟩ := eight_character
  rcases even_quadratic_two_power ha ϕ ϕ5 ϕ7 φ2' sq2' ev2' with triv | ⟨h8, hϕ8⟩
  · refine ⟨cD, wD, fun g ↦ ?_⟩
    rw [main, triv, MonoidHom.one_apply, one_mul]
  · have wE := cEight_weight np (h8.trans d2)
    refine ⟨cD + cEight, weight_add wD wE, fun g ↦ ?_⟩
    rw [main, hϕ8, MonoidHom.comp_apply, diagonalUnit_chain d2 h8, ← hϕ,
      ← etaChar_restrict np (h8.trans d2) cEight cEight_support (cEight_weight (by decide) dvd_rfl) wE,
      etaChar_add wD wE, mul_comm]

/-! ### The realization -/

/-- Paper, Lemma class4: a two-primary congruence character of `Γ₀(N)`, `4 ∣ N`, compatible
with complex conjugation and trivial on `-1`, is the multiplier of a weight-zero eta cube. -/
theorem fourLevel_realization {N m k : ℕ} (np : 0 < N) (four : 4 ∣ N) (mp : 0 < m)
    (χ : Gamma0 N →* ℂˣ) (per : CongruenceAt m χ) (kill : ∀ g, χ g ^ (2^k) = 1)
    (hrefl : χ.comp (reflectGammaZero N) = χ⁻¹) (central : χ (negativeId N) = 1) :
    ∃ (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0), ∀ g, χ g = etaChar c w g := by
  obtain ⟨h, hN⟩ : ∃ h, N = 2*h := ⟨N/2, by omega⟩
  have heven : 2 ∣ h := by omega
  have hp : 0 < h := by omega
  have d1 : 2*1 ∣ N := ⟨h, by omega⟩
  have dh : 2*h ∣ N := ⟨1, by omega⟩
  have w1 := pair_dilated_weight (δ := 1) np one_pos d1
  have wh := pair_dilated_weight (δ := h) np hp dh
  let θ1 := etaChar (pair 1 (2*1)) w1
  let θh := etaChar (pair h (2*h)) wh
  let T := translation N
  let L := lowerGenerator N
  have θ1T : θ1 T = zetaEight := by rw [show θ1 T = zetaEight^1 from dilatedTheta_T np one_pos d1, pow_one]
  have θ1L : θ1 L = zetaEight^h := by
    rw [show θ1 L = zetaEight^(N/(2*1)) from dilatedTheta_L np one_pos d1]
    congr 1; omega
  have θhT : θh T = zetaEight^h := dilatedTheta_T np hp dh
  have θhL : θh L = zetaEight := by
    rw [show θh L = zetaEight^(N/(2*h)) from dilatedTheta_L np hp dh, hN, Nat.div_self (by omega), pow_one]
  obtain ⟨eT, eL⟩ := parabolic_eighth np mp χ per kill
  have prim : IsPrimitiveRoot zetaEight 8 := zetaEight_primitive
  have powers {y : ℂˣ} (hy : y^8 = 1) : ∃ i < 8, zetaEight^i = y := by
    have root : (y : ℂ)^8 = 1 := by rw [← Units.val_pow_eq_pow_val, hy]; rfl
    obtain ⟨i, hi, e⟩ := (IsPrimitiveRoot.coe_units_iff.mpr prim).eq_pow_of_pow_eq_one root
    exact ⟨i, hi, Units.ext (by simpa using e)⟩
  obtain ⟨x, _, hx⟩ := powers eT
  obtain ⟨y, _, hy⟩ := powers eL
  obtain ⟨t, rfl⟩ := heven
  let u := 1 + 7*(2*t)*(2*t)
  let α := u*(x + 7*(2*t)*y)
  let β := u*(y + 7*(2*t)*x)
  have mα : (α + (2*t)*β) % 8 = x % 8 := by
    have : α + (2*t)*β = x + 8*(x*(7*t^2 + 98*t^4) + u*(2*t)*y) := by simp only [α, β, u]; ring
    rw [this]; omega
  have mβ : ((2*t)*α + β) % 8 = y % 8 := by
    have : (2*t)*α + β = y + 8*(y*(7*t^2 + 98*t^4) + u*(2*t)*x) := by simp only [α, β, u]; ring
    rw [this]; omega
  let ξ := θ1^α * θh^β
  have ξT : ξ T = χ T := by
    change θ1 T ^ α * θh T ^ β = _
    rw [θ1T, θhT, ← pow_mul, ← pow_add, ← hx, mul_comm (2*t) β]
    exact pow_congr_eight zetaEight_eighth (by rw [mul_comm β]; exact mα)
  have ξL : ξ L = χ L := by
    change θ1 L ^ α * θh L ^ β = _
    rw [θ1L, θhL, ← pow_mul, ← pow_add, ← hy]
    exact pow_congr_eight zetaEight_eighth mβ
  let χ₂ := χ * ξ⁻¹
  have χ₂T : χ₂ T = 1 := by
    change χ T * (ξ T)⁻¹ = 1
    rw [ξT, mul_inv_cancel]
  have χ₂L : χ₂ L = 1 := by
    change χ L * (ξ L)⁻¹ = 1
    rw [ξL, mul_inv_cancel]
  obtain ⟨m1, m1p, per1⟩ := etaChar_congruence np _ w1
  obtain ⟨mh, mhp, perh⟩ := etaChar_congruence np _ wh
  have per₂ : CongruenceAt (m*m1*mh) χ₂ := by
    have cχ : CongruenceAt (m*m1*mh) χ := congruence_mono per ⟨m1*mh, by ring⟩
    have c1 : CongruenceAt (m*m1*mh) θ1 := congruence_mono per1 ⟨m*mh, by ring⟩
    have ch : CongruenceAt (m*m1*mh) θh := congruence_mono perh ⟨m*m1, by ring⟩
    exact congruence_mul cχ (congruence_inv (congruence_mul (congruence_pow c1 α) (congruence_pow ch β)))
  obtain ⟨φ, hφ⟩ := character_of_trivial_parabolics np (by positivity) χ₂ per₂ χ₂T χ₂L
  have val (g : Gamma0 N) : χ₂ g = φ (diagonalUnit N g) := (DFunLike.congr_fun hφ g).symm
  -- reflection: `φ` is quadratic
  have refl1 := etaChar_reflect np _ w1
  have reflh := etaChar_reflect np _ wh
  have refl₂ (g : Gamma0 N) : χ₂ (reflectGammaZero N g) = (χ₂ g)⁻¹ := by
    have a := DFunLike.congr_fun hrefl g
    have b := DFunLike.congr_fun refl1 g
    have c := DFunLike.congr_fun reflh g
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply] at a b c
    change χ _ * (θ1 _ ^ α * θh _ ^ β)⁻¹ = (χ g * (θ1 g ^ α * θh g ^ β)⁻¹)⁻¹
    rw [a, b, c]
    simp only [mul_inv, inv_pow, inv_inv]
    rfl
  have sq (u : (ZMod N)ˣ) : (φ u)^2 = 1 := by
    obtain ⟨g, rfl⟩ := diagonalUnit_surjective np u
    have diag : diagonalUnit N (reflectGammaZero N g) = diagonalUnit N g := Units.ext rfl
    have e := refl₂ g
    rw [val, val, diag] at e
    rw [pow_two]
    nth_rewrite 2 [e]
    exact mul_inv_cancel _
  have ev : φ (-1) = 1 := by
    rw [← diagonalUnit_negative, ← val]
    change χ _ * (θ1 _ ^ α * θh _ ^ β)⁻¹ = 1
    rw [central, show θ1 (negativeId N) = 1 from etaChar_negative _ _,
      show θh (negativeId N) = 1 from etaChar_negative _ _]
    simp
  obtain ⟨c, w, hc⟩ := dirichlet_realization_four np four φ sq ev
  let total := c + (α • pair 1 (2*1) + β • pair (2*t) (2*(2*t)))
  have wT : ∑ d ∈ N.divisors, total d = 0 := weight_add w (weight_add (weight_nsmul w1 α) (weight_nsmul wh β))
  refine ⟨total, wT, fun g ↦ ?_⟩
  rw [etaChar_add w (weight_add (weight_nsmul w1 α) (weight_nsmul wh β)),
    etaChar_add (weight_nsmul w1 α) (weight_nsmul wh β), etaChar_nsmul w1, etaChar_nsmul wh, ← hc, ← val]
  change χ g = χ g * (θ1 g ^ α * θh g ^ β)⁻¹ * (θ1 g ^ α * θh g ^ β)
  rw [inv_mul_cancel_right]

end OggCES.J0.DyadicCharacter
