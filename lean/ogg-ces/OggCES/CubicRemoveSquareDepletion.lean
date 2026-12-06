import OggCES.CubicNormThreeSplit

/-! # Removing a depleted-prime condition using the lower rational norm -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier PadicDisc ParabolicNorm FourierDivisor LargePrime

/-- At r² ∣ rM, if the lower level splits and all r-depleted functions split at the
upper level, subtracting a multiple of the rational norm twist removes the depletion
hypothesis. This also applies to primes congruent to two modulo three. -/
theorem factorization_of_square_depletion {r M : ℕ} [Fact r.Prime] (mp : 0 < M)
    (bad : r ∣ M) (away : r ≠ 3) (lower : OggCES.UnitFactorization (openDivisor mp.ne') 3)
    (depleted : ∀ g : Functions (r*M),
      Allowed (openDivisor (Nat.mul_pos (Fact.out (p := r.Prime)).pos mp).ne') 3 g →
      patternU r (rationalFourierPattern 3 (r*M) g) = 0 →
      Splits (openDivisor (Nat.mul_pos (Fact.out (p := r.Prime)).pos mp).ne') 3 g) :
    OggCES.UnitFactorization (openDivisor (Nat.mul_pos (Fact.out (p := r.Prime)).pos mp).ne') 3 := by
  intro f D hd
  let prime : r.Prime := Fact.out
  let np := Nat.mul_pos prime.pos mp
  let k := ((r : ZMod 3)⁻¹).val
  let F := fieldNorm mp prime f
  let δ := (Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  let H := normTwist mp prime f
  let g := f-k • H
  obtain ⟨W, hw⟩ := normTwist_allowed (r := r) mp f (show Allowed (openDivisor np.ne') 3 f from ⟨D, hd⟩)
  change openDivisor np.ne' H = 3 • W at hw
  have ga : Allowed (openDivisor np.ne') 3 g := by
    refine ⟨D-k • W, ?_⟩
    change openDivisor np.ne' (f-k • H) = _
    rw [map_sub, map_nsmul, hd, hw, nsmul_sub, smul_comm k 3]
  let e := rationalFourierPattern 3 (r*M) f
  have pg : rationalFourierPattern 3 (r*M) g = depletion r e := by
    change rationalFourierPattern 3 (r*M) (f-k • normTwist mp prime f) = _
    rw [map_sub, map_nsmul, normTwist_pattern 3 mp bad]
    funext n
    change e n - k • (patternB r (patternU r e) n) = e n - (r : ZMod 3)⁻¹ * patternB r (patternU r e) n
    rw [nsmul_eq_mul, show (k : ZMod 3) = (r : ZMod 3)⁻¹ from ZMod.natCast_zmod_val _]
  have dg : patternU r (rationalFourierPattern 3 (r*M) g) = 0 := by
    rw [pg]
    exact patternU_depletion _ prime.pos (cast_ne_zero_of_prime prime away)
  have df : openDivisor mp.ne' F = 3 • BadHecke.pushDivisor (r := r) mp D := by
    rw [show openDivisor mp.ne' F = _ from fieldNorm_divisor mp prime f, hd, map_nsmul]
  obtain ⟨u, h, du, fac⟩ := lower F _ df
  have eqn : H = δ u + 3 • δ h := by change δ F = _; rw [fac, map_add, map_nsmul]
  have unit : openDivisor np.ne' (δ u) = 0 := by
    change openDivisor np.ne' ((Units.map (degeneracy prime.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive u) = 0
    rw [Degeneracy.pull_principal mp.ne' np.ne', du, map_zero]
  have split : Splits (openDivisor np.ne') 3 (k • H) := by
    refine ⟨k • δ u, k • δ h, by rw [map_nsmul, unit, nsmul_zero], ?_⟩
    rw [eqn, nsmul_add, smul_comm k 3]
  change Splits (openDivisor np.ne') 3 f
  simpa only [g, sub_add_cancel] using splits_add (depleted g ga dg) split

end OggCES.J0.CubicDescent

