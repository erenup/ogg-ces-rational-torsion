import OggCES.OddSquareEtaUnit
import OggCES.DyadicEtaTwistFourier
import OggCES.SupportedPatternInduction
import OggCES.DegeneracyPullback
import OggCES.CuspOrderMatrix

/-! # Binary Euler exponents of the rational correction for a dilated eta twist -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open IntegralFourier FourierDivisor TraceCongruence PadicDisc

/-- Pull a rational unit back by the map sending the upper half-plane coordinate to `d*z`. -/
def dilatedUnit {S L d : ℕ} (dp : 0 < d) (level : d*S ∣ L) (u : Functions S) : Functions L :=
  (Units.map (degeneracy dp.ne' level).toMonoidHom).toAdditive u

theorem rational_pattern_dilated_unit {p S L d : ℕ} [Fact p.Prime] (dp : 0 < d)
    (level : d*S ∣ L) (u : Functions S) (n : ℕ) :
    rationalFourierPattern p L (dilatedUnit dp level u) n = patternB d (rationalFourierPattern p S u) n := by
  let E (K : ℕ) := (padic p).comp (fourier K)
  have h : (E L (dilatedUnit dp level u)).toMul =
      Units.map (Weierstrass.expandFrac p d dp.ne').toMonoidHom (E S u).toMul := by
    apply Units.ext
    exact specialize_substitute p d dp.ne' u.toMul.val.val
  change EulerRoot.pattern p (Weierstrass.unitPart (E L (dilatedUnit dp level u)).toMul).val n = _
  rw [h, Weierstrass.unitPart_expand]
  exact congrFun (EulerRoot.pattern_expand p d dp.ne' _ (Weierstrass.constant_unitPart _)) n

theorem eta_dilation_level {S N L : ℕ} (level : S*N ∣ L) (d : LevelDivisors N) : d.val*S ∣ L := by
  rw [Nat.mul_comm]
  exact (Nat.mul_dvd_mul_left S (Nat.dvd_of_mem_divisors d.property)).trans level

/-- The product, in additive unit notation, of the rational eta ratios with their prescribed powers. -/
def etaDilationUnit {S N L : ℕ} (level : S*N ∣ L) (u : Functions S) (c : ℕ → ℤ) : Functions L :=
  ∑ d : LevelDivisors N, c d.val • dilatedUnit (Nat.pos_of_mem_divisors d.property) (eta_dilation_level level d) u

theorem eta_dilation_unit_divisor {S N L : ℕ} (sp : 0 < S) (lp : 0 < L)
    (level : S*N ∣ L) (u : Functions S) (c : ℕ → ℤ) (hu : openDivisor sp.ne' u = 0) :
    openDivisor lp.ne' (etaDilationUnit level u c) = 0 := by
  unfold etaDilationUnit
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro d _
  rw [map_zsmul]
  change c d.val • openDivisor lp.ne' ((Units.map _).toAdditive u) = 0
  rw [Degeneracy.pull_principal sp.ne', hu, map_zero, smul_zero]

/-- Away from multiples of `r`, the correction has exactly the Euler exponents of the twist. -/
theorem eta_dilation_unit_pattern_away {r N L : ℕ} (level : r^2*N ∣ L)
    (u : Functions (r^2)) (c : ℕ → ℤ)
    (hu : ∀ n, rationalFourierPattern 2 (r^2) u n = if r^2 ∣ n then 0 else 1)
    {n : ℕ} (np : 0 < n) (away : ¬ r ∣ n) :
    rationalFourierPattern 2 L (etaDilationUnit level u c) n = twistPattern N c n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  rw [twistPattern_succ]
  simp only [etaDilationUnit, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
    rational_pattern_dilated_unit, patternB]
  have term (d : LevelDivisors N) :
      c d.val • (if d.val ∣ m+1 then rationalFourierPattern 2 (r^2) u ((m+1)/d.val) else 0) =
        (if d.val ∣ m+1 then (c d.val : ZMod 2) else 0) := by
    split_ifs with hd
    · have h : ¬ r^2 ∣ (m+1)/d.val := fun hs ↦
        away (((dvd_pow_self r (by decide : 2 ≠ 0)).trans hs).trans (Nat.div_dvd_of_dvd hd))
      rw [hu, if_neg h, zsmul_eq_mul, mul_one]
    · exact smul_zero _
  rw [Finset.sum_congr rfl (fun d _ ↦ term d),
    Finset.sum_coe_sort (s := N.divisors) (f := fun d : ℕ ↦ if d ∣ m+1 then (c d : ZMod 2) else 0)]
  simp [etaExponent, Finset.sum_filter]

end OggCES.J0.DyadicCharacter

