import OggCES.DyadicTwistDilationQuotient
import OggCES.DyadicSupportedTwistRoot
import OggCES.DyadicTwistedInductionBase
import OggCES.DyadicTwistedFourierPattern

/-! # The eighth power of the dilated twist as a rational radicand -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter UpperHalfPlane CongruenceFourier CongruenceSubgroup CubicCharacter CubicDescent
  IntegralFourier FourierDivisor PadicDisc LargePrime
open scoped Topology

theorem twist_eighth_tower_unit {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ u : Functions N, openDivisor np.ne' u = 0 ∧ fieldEmbedding N u.toMul.val = (twistGenerator np odd c w).value^8 := by
  obtain ⟨u, ⟨i, hi, vi⟩, du, _⟩ := etaTwist_eighth_rational np c w
  refine ⟨u, du, ?_⟩
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  change interiorGerm z (rationalFixedEmbedding N u.toMul.val).val = _
  rw [← vi, map_pow, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (.of_forall fun q ↦ congrFun hi (ofComplex q))

theorem even_interior_dilation {r N : ℕ} (rp : 0 < r) (f : Functions N) (inside : InteriorMultiple 2 f) :
    InteriorMultiple 2 (dilatedUnit rp (dvd_refl (r*N)) f) := by
  intro z
  have val := congrArg (towerValuation (dilatePoint r rp z)) (divide_degeneracy rp (dvd_refl (r*N)) f.toMul.val)
  rw [towerValuation_divide, divide_dilatePoint] at val
  exact (congrArg (fun t ↦ (2 : ℤ) ∣ -WithZero.log t) val).mpr (inside (dilatePoint r rp z))

set_option maxHeartbeats 800000 in
/-- The model at level 8N has no elliptic ramification of even order. The rational
eighth power on this model has open divisor divisible by sixteen, and its width-one
Fourier series is precisely the eighth power of the given width-eight series. -/
theorem rational_sixteenth_radicand {N : ℕ} (np : 0 < N) (odd : Odd N) (f : Functions N)
    (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ a : Functions (8*N), Allowed (openDivisor (Nat.mul_pos (by decide : 0 < 8) np).ne') 16 a ∧
      towerDivide (by decide : 0 < 8) (fieldEmbedding (8*N) a.toMul.val) = (twistedValue np odd f c w)^8 ∧
      (fourier (8*N) a).toMul = (twistedWidthEight f c)^8 := by
  have ep : 0 < 8 := by decide
  have lp := Nat.mul_pos ep np
  obtain ⟨u, du, eqn⟩ := twist_eighth_tower_unit np odd c w
  let F := dilatedUnit ep (dvd_refl (8*N)) f
  let U := dilatedUnit ep (dvd_refl (8*N)) u
  let a := 8 • F + U
  have df := (open_iff_even_interior lp (no_root_neg_one_of_four ((by decide : 4 ∣ 8).trans (dvd_mul_right ..))) F).mpr
    (even_interior_dilation ep f inside)
  have dU : openDivisor lp.ne' U = 0 := by
    change openDivisor _ ((Units.map _).toAdditive u) = _
    rw [Degeneracy.pull_principal np.ne', du, map_zero]
  have power : towerDivide ep (fieldEmbedding (8*N) a.toMul.val) = (twistedValue np odd f c w)^8 := by
    change towerDivide ep (fieldEmbedding (8*N) (F.toMul.val^8 * U.toMul.val)) = _
    rw [map_mul, map_pow, map_mul, map_pow]
    change (towerDivide ep (rationalFixedEmbedding (8*N) (degeneracy _ _ f.toMul.val)).val)^8 *
      towerDivide ep (rationalFixedEmbedding (8*N) (degeneracy _ _ u.toMul.val)).val = _
    rw [divide_degeneracy, divide_degeneracy, twistedValue, mul_pow]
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
    rw [map_pow, map_pow, twistedWidthEight_value np odd f c w]
    exact eqn'

end OggCES.J0.DyadicCharacter

