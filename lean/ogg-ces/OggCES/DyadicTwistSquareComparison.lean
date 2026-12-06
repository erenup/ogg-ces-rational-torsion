import OggCES.DyadicTwistDilationQuotient

/-! # Pattern comparison for the square factor in Lemma D2 -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function UpperHalfPlane IntegralFourier CongruenceFourier CubicCharacter PadicDisc

theorem dilations_commute {r s : ℕ} (rp : 0 < r) (sp : 0 < s) (x : tower) :
    towerMultiply rp (towerMultiply sp x) = towerMultiply sp (towerMultiply rp x) := by
  obtain ⟨i, rfl⟩ := TowerGenerator.value_surjective x
  simp only [towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  simp only [TowerGenerator.multiply_function]
  funext z
  apply congrArg i.f
  apply UpperHalfPlane.ext
  change (s : ℂ)*((r : ℂ)*z) = (r : ℂ)*((s : ℂ)*z)
  ring

/-- If two actual eta-twisted functions differ after dilation by a tower square, their
Euler patterns differ by the same dilation. This proves Step 6 of D2 whenever the
two upper and lower presentations have been obtained. -/
theorem twisted_dilation_pattern_of_square {r M : ℕ} (rp : 0 < r) (orr : Odd r)
    (mp : 0 < M) (om : Odd M) (f : Functions (r*M)) (h : Functions M)
    (c e : ℕ → ℤ) (wc : ∑ d ∈ (r*M).divisors, c d = 0) (we : ∑ d ∈ M.divisors, e d = 0)
    {k : tower} (fac : twistedValue (Nat.mul_pos rp mp) (orr.mul om) f c wc =
      towerMultiply rp (twistedValue mp om h e we) * k^2) :
    rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c =
      patternB r (rationalFourierPattern 2 M h + twistPattern M e) := by
  let np := Nat.mul_pos rp mp
  let odd := orr.mul om
  let a := twistedValue np odd f c wc
  let b := twistedValue mp om h e we
  have nb : b ≠ 0 := twisted_value_ne_zero mp om h e we
  funext n
  cases n with
  | zero =>
    have zero {K : ℕ} (u : Functions K) (d : ℕ → ℤ) :
        (rationalFourierPattern 2 K u + twistPattern K d) 0 = 0 := add_zero (0 : ZMod 2)
    rw [patternB, if_pos (dvd_zero r), Nat.zero_div, zero f c, zero h e]
  | succ n =>
    let t := 2*(n+1)+1
    have tp : 0 < t := by dsimp [t]; omega
    have ot : Odd t := ⟨n+1, rfl⟩
    have away {j : ℕ} (jp : 0 < j) (le : j ≤ n+1) : ¬ t ∣ j := fun hj ↦ by
      have := Nat.le_of_dvd jp hj
      dsimp [t] at this
      omega
    let s := t^2
    have sp : 0 < s := pow_pos tp _
    let L := s*(r*M)
    have level : r*(s*M) ∣ L := by
      change r*(s*M) ∣ s*(r*M)
      rw [Nat.mul_left_comm]
    obtain ⟨A, va, pa⟩ := rational_twist_dilation_quotient tp ot np odd f c wc
    obtain ⟨B, vb, pb⟩ := rational_twist_dilation_quotient tp ot mp om h e we
    let D := dilatedUnit rp level B
    let W := A-D
    have vD : fieldEmbedding L D.toMul.val = towerMultiply rp (b / towerMultiply sp b) := by
      change (rationalFixedEmbedding L (degeneracy _ _ B.toMul.val)).val = _
      rw [← multiply_degeneracy]
      exact congrArg (towerMultiply rp) vb
    have nb' : towerMultiply rp (b / towerMultiply sp b) ≠ 0 :=
      (map_ne_zero _).mpr (div_ne_zero nb ((map_ne_zero _).mpr nb))
    have sq : (k / towerMultiply sp k)^2 = fieldEmbedding L W.toMul.val := by
      rw [show W.toMul.val = A.toMul.val / D.toMul.val by simp only [W, toMul_sub, Units.val_div_eq_div_val]]
      rw [map_div₀, vD]
      apply (eq_div_iff nb').mpr
      rw [va, fac, map_mul, map_pow, mul_div_mul_comm, div_pow, map_div₀,
        dilations_commute rp sp b]
      exact mul_comm _ _
    have eqn := congrFun (pattern_zero_of_odd_tower_square (Nat.mul_pos sp np) (ot.pow.mul odd) W sq) (n+1)
    change rationalFourierPattern 2 L (A - D) (n+1) = 0 at eqn
    rw [map_sub, Pi.sub_apply, sub_eq_zero, rational_pattern_dilated_unit] at eqn
    have ha := pa (n+1) (Nat.succ_pos n) (away (Nat.succ_pos n) le_rfl)
    rw [← ha, eqn]
    by_cases dr : r ∣ n+1
    · have jp := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) dr) rp
      simp only [patternB, if_pos dr]
      exact pb _ jp (away jp (Nat.div_le_self _ _))
    · simp [patternB, dr]

end OggCES.J0.DyadicCharacter

