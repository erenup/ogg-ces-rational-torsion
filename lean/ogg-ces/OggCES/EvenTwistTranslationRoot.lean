import OggCES.AllLevelTwistedSquareCriterion
import OggCES.DyadicSupportedTwistRoot

/-! # The translation square root of Lemma D2 at every level

The odd-level statements `eta_dilation_unit_identity`, `dilated_twist_shift_square`
and `supported_twist_translation_square` only use the level through the eta twist
generator. Here they are restated for the all-level generator `etaTwistGenerator`,
so that the lower level may be even. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter Function UpperHalfPlane ModularForm ModularGroup CongruenceFourier CongruenceSubgroup
  CubicCharacter CubicDescent IntegralFourier FourierDivisor PadicDisc LargePrime DyadicCohomology
open scoped Topology MatrixGroups

/-- All-level form of `eta_dilation_unit_identity`. -/
theorem eta_dilation_unit_identity_all {S N L : ℕ} (sp : 0 < S) (np : 0 < N)
    (level : S*N ∣ L) (u : Functions S) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (rep : RationalUnit.RepresentsUnit u (fun z ↦ etaRatio S z^3)) :
    (etaTwistGenerator np c w).value = fieldEmbedding L (etaDilationUnit level u c).toMul.val *
      towerMultiply sp (etaTwistGenerator np c w).value := by
  classical
  obtain ⟨i, hi, vi⟩ := rep
  let z : ℍ := ⟨Complex.I, by simp⟩
  let E := ((DiscCenter.germs (z : ℂ)).subtype.comp (interiorGerm z)).comp (fieldEmbedding L)
  let Q : (ℂ → ℂˣ) →* (Germ (𝓝[≠] (z : ℂ)) ℂ)ˣ :=
    (Units.map (Germ.coeMulHom _)).comp MulEquiv.piUnits.symm.toMonoidHom
  let B (d : LevelDivisors N) (q : ℂ) : ℂˣ :=
    let p := dilatePoint d.val (Nat.pos_of_mem_divisors d.property) (ofComplex q)
    Units.mk0 (etaRatio S p^3) (pow_ne_zero _ (div_ne_zero (eta_ne_zero p.im_pos)
      (eta_ne_zero (dilatePoint S sp p).im_pos)))
  have each (d : LevelDivisors N) : Units.map E.toMonoidHom
      (dilatedUnit (Nat.pos_of_mem_divisors d.property) (eta_dilation_level level d) u).toMul = Q (B d) := by
    apply Units.ext
    change (interiorGerm z ((rationalFixedEmbedding L (degeneracy _ _ u.toMul.val)).val)).val = _
    rw [← multiply_degeneracy, ← vi, towerMultiply_generator, interiorGerm_generator]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro q
    change (i.multiply _).f (ofComplex q) = _
    rw [TowerGenerator.multiply_function]
    exact congrFun hi _
  have prod : Units.map E.toMonoidHom (etaDilationUnit level u c).toMul =
      Q (∏ d : LevelDivisors N, (B d)^(c d.val)) := by
    simp only [etaDilationUnit, toMul_sum, toMul_zsmul, map_prod, map_zpow, each]
  apply (interiorGerm z).injective
  rw [map_mul, towerMultiply_generator, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  change _ = (Units.map E.toMonoidHom (etaDilationUnit level u c).toMul).val * _
  rw [prod]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro q
  change etaTwist N c (ofComplex q) =
    (((∏ d : LevelDivisors N, (B d)^(c d.val)) q : ℂˣ) : ℂ) *
      ((etaTwistGenerator np c w).multiply sp).f (ofComplex q)
  rw [TowerGenerator.multiply_function]
  simpa only [Finset.prod_apply, Pi.pow_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, B,
    comp_apply, Units.val_mk0, etaTwistGenerator] using eta_twist_dilation_product (N := N) sp c (ofComplex q)

/-- All-level form of `dilated_twist_shift_square`. -/
theorem dilated_twist_shift_square_all {r N : ℕ} (rp : 0 < r) (np : 0 < N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    let v := towerMultiply (pow_pos rp 2) (etaTwistGenerator np c w).value
    ∃ b : Mu, rationalShift rp v = (towerMu b).val^2 * v := by
  let g : Gamma0 N := (levelTranslation N)^(r : ℤ)
  let a : Mu := etaDyadicScalar c w g
  obtain ⟨b, hb⟩ := mu_has_roots a 2 (by decide)
  have hpow : (towerMu b).val^2 = (towerMu a).val := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hb]
  have h := etaTwistGenerator_slash np c w g
  change modularSlash (T^(r : ℤ)) _ = _ at h
  dsimp only
  refine ⟨b, ?_⟩
  rw [shift_square_dilation, h, map_mul, multiply_tower_mu, hpow]

/-- All-level form of `supported_twist_translation_square`: if the binary pattern of an
eta-twisted function with even interior orders is supported on the multiples of an odd
`r`, its translation quotient by `1/r` is a square in the congruence tower. -/
theorem supported_twist_translation_square_all {r N : ℕ} (rp : 0 < r) (orr : Odd r)
    (np : 0 < N) (f : Functions N) (inside : InteriorMultiple 2 f)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (support : ∀ n > 0, ¬ r ∣ n → rationalFourierPattern 2 N f n + twistPattern N c n = 0) :
    ∃ y : tower, y^2 = rationalShift rp (etaTwistedFunction np f c w) / etaTwistedFunction np f c w := by
  let s := r^2
  let L := 4*(s*N)
  have sp : 0 < s := pow_pos rp _
  have lp : 0 < L := Nat.mul_pos (by decide) (Nat.mul_pos sp np)
  have level : s*N ∣ L := dvd_mul_left _ _
  have lev : N ∣ L := (dvd_mul_left N s).trans level
  obtain ⟨u, rep, du, pu⟩ := odd_square_eta_cube_unit (N := s) sp orr (dvd_refl s)
  let U := etaDilationUnit level u c
  let F := Forgetful.pullFunctions lev f + U
  let v := (etaTwistGenerator np c w).value
  let V := towerMultiply sp v
  have dU : openDivisor lp.ne' U = 0 := eta_dilation_unit_divisor sp lp level u c du
  have dF : Allowed (openDivisor lp.ne') 2 F := by
    have h : InteriorMultiple 2 (Forgetful.pullFunctions lev f) := by
      intro z
      simpa only [fieldEmbedding_pullFunctions] using inside z
    obtain ⟨D, hD⟩ := (open_iff_even_interior lp (no_root_neg_one_of_four (dvd_mul_right 4 _)) _).mpr h
    exact ⟨D, by simpa only [F, map_add, dU, add_zero] using hD⟩
  have pF (n : ℕ) (hn : 0 < n) (away : ¬ r ∣ n) : rationalFourierPattern 2 L F n = 0 := by
    rw [show F = Forgetful.pullFunctions lev f + U from rfl, map_add, Pi.add_apply, pattern_forget,
      eta_dilation_unit_pattern_away level u c pu hn away]
    exact support n hn away
  obtain ⟨y, hy⟩ := translated_tower_root_of_integerCDT CDT.WeakFields.integerCDT lp rp F.toMul.val
    (fun e ↦ F.toMul.ne_zero (Subtype.ext e)) ((openDivisor_multiple_iff lp.ne' F 2).mp dF) pF
  let x := fieldEmbedding L F.toMul.val
  change y^2 = rationalShift rp x / x at hy
  have hx : x = fieldEmbedding N f.toMul.val * fieldEmbedding L U.toMul.val := by
    change fieldEmbedding L ((Forgetful.pullFunctions lev f).toMul.val * U.toMul.val) = _
    rw [map_mul, fieldEmbedding_pullFunctions]
  have fac : fieldEmbedding N f.toMul.val * v = x * V := by
    calc
      _ = fieldEmbedding N f.toMul.val * (fieldEmbedding L U.toMul.val * V) :=
        congrArg _ (eta_dilation_unit_identity_all sp np level u c w rep)
      _ = x * V := by rw [hx, mul_assoc]
  have nv : v ≠ 0 := etaTwistGenerator_ne_zero np c w
  have nV : V ≠ 0 := (map_ne_zero _).mpr nv
  obtain ⟨b, hb⟩ := dilated_twist_shift_square_all rp np c w
  change rationalShift rp V = (towerMu b).val^2 * V at hb
  refine ⟨y*(towerMu b).val, ?_⟩
  change _ = rationalShift rp (fieldEmbedding N f.toMul.val * v) / (fieldEmbedding N f.toMul.val * v)
  rw [mul_pow, hy, fac, map_mul, hb, mul_div_mul_comm, mul_div_cancel_right₀ _ nV]

end OggCES.J0.DyadicCharacter
