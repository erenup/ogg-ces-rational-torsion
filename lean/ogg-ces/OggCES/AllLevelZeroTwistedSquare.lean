import OggCES.AllLevelTwistTowerArithmetic
import OggCES.DyadicTwistedEighthRational
import OggCES.OrdinaryCompositeCDT
import OggCES.TowerConstantRadicals

/-! # Square roots for zero twisted Fourier patterns at every positive level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter UpperHalfPlane CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent
  IntegralFourier FourierDivisor PadicDisc LargePrime PowerSeries
open scoped Topology

set_option maxHeartbeats 800000 in
/-- The model at level 8N has no elliptic ramification of even order. The rational
eighth power on this model has open divisor divisible by sixteen, and its width-one
Fourier series is precisely the eighth power of the given width-eight series. -/
theorem etaTwisted_sixteenth_radicand {N : ℕ} (np : 0 < N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ a : Functions (8*N), Allowed (openDivisor (Nat.mul_pos (by decide : 0 < 8) np).ne') 16 a ∧
      towerDivide (by decide : 0 < 8) (fieldEmbedding (8*N) a.toMul.val) = (etaTwistedFunction np f c w)^8 ∧
      (fourier (8*N) a).toMul = (twistedWidthEight f c)^8 := by
  have ep : 0 < 8 := by decide
  have lp := Nat.mul_pos ep np
  obtain ⟨u, du, eqn⟩ := etaTwistGenerator_rational_eighth np c w
  let F := dilatedUnit ep (dvd_refl (8*N)) f
  let U := dilatedUnit ep (dvd_refl (8*N)) u
  let a := 8 • F + U
  have df := (open_iff_even_interior lp (no_root_neg_one_of_four ((by decide : 4 ∣ 8).trans (dvd_mul_right ..))) F).mpr
    (even_interior_dilation ep f inside)
  have dU : openDivisor lp.ne' U = 0 := by
    change openDivisor _ ((Units.map _).toAdditive u) = _
    rw [Degeneracy.pull_principal np.ne', du, map_zero]
  have power : towerDivide ep (fieldEmbedding (8*N) a.toMul.val) = (etaTwistedFunction np f c w)^8 := by
    change towerDivide ep (fieldEmbedding (8*N) (F.toMul.val^8 * U.toMul.val)) = _
    rw [map_mul, map_pow, map_mul, map_pow]
    change (towerDivide ep (rationalFixedEmbedding (8*N) (degeneracy _ _ f.toMul.val)).val)^8 *
      towerDivide ep (rationalFixedEmbedding (8*N) (degeneracy _ _ u.toMul.val)).val = _
    rw [divide_degeneracy, divide_degeneracy, etaTwistedFunction, mul_pow]
    exact congrArg ((fieldEmbedding N f.toMul.val)^8 * ·) eqn
  refine ⟨a, ?_, power, ?_⟩
  · obtain ⟨D, hd⟩ := df
    refine ⟨D, ?_⟩
    rw [show a = 8 • F + U from rfl, map_add, map_nsmul, hd, dU, add_zero, smul_smul]
    rfl
  · have eqn' := congrArg Subtype.val power
    change divideHahn ep (embedAt one_pos (specialize ℂ a.toMul.val.val)) = _ at eqn'
    rw [divideHahn_embed] at eqn'
    apply Units.ext
    apply (specialize ℂ).injective
    apply (embedAt (w:=8) ep).injective
    change embedAt ep (specialize ℂ a.toMul.val.val) = embedAt ep (specialize ℂ ((twistedWidthEight f c).val^8))
    rw [map_pow, map_pow, etaTwistedFunction_expansion np f c w]
    exact eqn'

/-- The converse to the binary square-pattern implication for twisted functions.
The eighth power on level 8N gives a rational sixteenth-root problem. At 2
the normalized width-eight unit is a square by hypothesis. -/
theorem etaTwisted_square_of_zero_pattern {N : ℕ} (np : 0 < N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (zero : rationalFourierPattern 2 N f + twistPattern N c = 0) :
    ∃ y : tower, y^2 = etaTwistedFunction np f c w := by
  have ep : 0 < 8 := by decide
  have lp := Nat.mul_pos ep np
  obtain ⟨a, allowed, fac, expan⟩ := etaTwisted_sixteenth_radicand np f inside c w
  have nz : a.toMul.val.val ≠ 0 := fun h ↦ a.toMul.ne_zero (Subtype.ext h)
  let t := twistedWidthEight f c
  let z := (padic 2 (Additive.ofMul t)).toMul
  have pat : Weierstrass.pattern 2 (Additive.ofMul z) = 0 := by
    change Weierstrass.pattern 2 (padic 2 (Additive.ofMul (twistedWidthEight f c))) = _
    rw [twistedWidthEight_pattern, zero]
    funext n
    simp [patternB]
  obtain ⟨H, h0, h2⟩ := (EulerRoot.padic_root_iff_pattern_zero 2 _ (Weierstrass.constant_unitPart z)).mpr pat
  let P := Units.map (specialize ℤ_[2]).toMonoidHom
  have expansion : fourierUnit 2 a.toMul.val nz = z^8 := by
    rw [show fourierUnit 2 a.toMul.val nz = P (fourier (8*N) a).toMul from Units.ext rfl, expan, map_pow]
    rfl
  have units (p : ℕ) [pr : Fact p.Prime] (dv : p ∣ 16) : ∃ U : Weierstrass.Series p, constantCoeff U = 1 ∧
      U^16 = (Weierstrass.unitPart (fourierUnit p a.toMul.val nz)).val := by
    have d : p ∣ 2 := pr.out.dvd_of_dvd_pow (show p ∣ 2^4 from dv)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pr.out Nat.prime_two).mp d
    refine ⟨H, h0, ?_⟩
    rw [show 16 = 2*8 by decide, pow_mul, h2, expansion, map_pow, Units.val_pow_eq_pow_val]
  obtain ⟨b, hb⟩ := Composite.tower_root_of_local_units CDT.WeakFields.integerCDT lp (by decide : 0 < 16) a.toMul.val nz
    ((openDivisor_multiple_iff lp.ne' a 16).mp allowed) units
  have root : (towerDivide ep b)^16 = (etaTwistedFunction np f c w)^8 := by
    rw [← map_pow, hb]
    exact fac
  exact square_of_sixteenth_eq_eighth (etaTwistedFunction_ne_zero np f c w) root

end OggCES.J0.DyadicCharacter
