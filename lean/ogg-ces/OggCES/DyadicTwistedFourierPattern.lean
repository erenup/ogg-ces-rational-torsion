import OggCES.DyadicEtaTwistPatterns
import OggCES.DyadicEtaTwistTower
import OggCES.SupportedPatternInduction
import OggCES.TowerMultiplyCoordinate
import OggCES.CubicRationalFactors

/-! # The Weierstrass pattern of a rational function times an eta twist -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open PowerSeries IntegralFourier CongruenceFourier CubicCharacter PadicDisc

private theorem regular_constant (N : ℕ) (c : ℕ → ℤ) :
    constantCoeff (expand 8 (by decide) (twistSeries N c))=1 := by
  simp [twistSeries,EulerRoot.constantCoeff_product]

private def regularUnit (N : ℕ) (c : ℕ → ℤ) : (PowerSeries ℤ)ˣ :=
  (isUnit_iff_constantCoeff.mpr ((regular_constant N c) ▸ isUnit_one)).unit

private theorem regularUnit_val (N : ℕ) (c : ℕ → ℤ) : (regularUnit N c).val = expand 8 (by decide) (twistSeries N c) :=
  IsUnit.unit_spec _

def twistFractionUnit (N : ℕ) (c : ℕ → ℤ) : Kˣ := Units.mk0 (twistFraction N c) (by
  have inc := IsFractionRing.injective (PowerSeries ℤ) K
  apply mul_ne_zero (zpow_ne_zero _ ((map_ne_zero_iff _ inc).mpr X_ne_zero))
  exact (map_ne_zero_iff _ inc).mpr ((regularUnit_val N c) ▸ (regularUnit N c).ne_zero))

/-- The integral Fourier fraction in the single common coordinate Q=q^(1/8). -/
def twistedWidthEight {N : ℕ} (f : Functions N) (c : ℕ → ℤ) : Kˣ :=
  Units.map (substitute 8 (by decide)).toMonoidHom (fourier N f).toMul * twistFractionUnit N c

theorem twistedWidthEight_value {N : ℕ} (np : 0<N) (odd : Odd N) (f : Functions N)
    (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d=0) :
    embedAt (w:=8) (by decide) (specialize ℂ (twistedWidthEight f c).val) =
      (fieldEmbedding N f.toMul.val * (twistGenerator np odd c w).value : tower).val := by
  change embedAt (w:=8) _ (specialize ℂ (substitute 8 _ f.toMul.val.val * twistFraction N c)) = _
  rw [map_mul,map_mul,specialize_substitute_complex (by decide : 0<8)]
  have h : embedAt (w:=8) (by decide) (changeWidth 8 (by decide) (specialize ℂ f.toMul.val.val)) =
      embedAt one_pos (specialize ℂ f.toMul.val.val) := embed_change one_pos (by decide : 0<8) _
  rw [h]
  rfl

private theorem twist_pattern_at_eight (N : ℕ) (c : ℕ → ℤ) :
    Weierstrass.pattern 2 (padic 2 (Additive.ofMul (twistFractionUnit N c))) = patternB 8 (twistPattern N c) := by
  let z := (padic 2 (Additive.ofMul (twistFractionUnit N c))).toMul
  let u := regularUnit N c
  have u0 : constantCoeff u.val=1 := (regularUnit_val N c) ▸ regular_constant N c
  have norm : (Weierstrass.unitPart z).val=map (Int.castRingHom ℤ_[2]) u.val := by
    apply Weierstrass.unitPart_of_laurent (twistOrder N c) u u0
    refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
    rw [div_self',one_mul]
    apply Units.ext
    change specialize ℤ_[2] (twistFraction N c) = _
    simp [twistFraction,Weierstrass.parameter,Weierstrass.seriesUnit,u,regularUnit_val]
  change EulerRoot.pattern 2 (Weierstrass.unitPart z).val = _
  rw [norm,show u.val = _ from regularUnit_val N c,map_expand]
  apply EulerRoot.pattern_expand
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
  simp [twistSeries,EulerRoot.constantCoeff_product]

/-- The actual fraction at width eight has no extra binary pattern from
the fractional leading power. At index 8n it has precisely the sum of
the two ordinary patterns, and at every other index it vanishes. -/
theorem twistedWidthEight_pattern {N : ℕ} (f : Functions N) (c : ℕ → ℤ) :
    Weierstrass.pattern 2 (padic 2 (Additive.ofMul (twistedWidthEight f c))) =
      patternB 8 (rationalFourierPattern 2 N f + twistPattern N c) := by
  let a := (Units.map (substitute 8 (by decide)).toMonoidHom (fourier N f).toMul)
  let z := (padic 2 (fourier N f)).toMul
  have first : (padic 2 (Additive.ofMul a)).toMul = Units.map (Weierstrass.expandFrac 2 8 (by decide)).toMonoidHom z := by
    apply Units.ext
    exact specialize_substitute 2 8 (by decide) f.toMul.val.val
  have e1 : Weierstrass.pattern 2 (padic 2 (Additive.ofMul a)) = patternB 8 (rationalFourierPattern 2 N f) := by
    change EulerRoot.pattern 2 (Weierstrass.unitPart (padic 2 (Additive.ofMul a)).toMul).val = _
    rw [first,Weierstrass.unitPart_expand]
    exact EulerRoot.pattern_expand 2 8 (by decide) _ (Weierstrass.constant_unitPart z)
  change Weierstrass.pattern 2 (padic 2 (Additive.ofMul a + Additive.ofMul (twistFractionUnit N c))) = _
  rw [map_add,map_add,e1,twist_pattern_at_eight]
  funext n
  by_cases d : 8 ∣ n <;> simp [patternB,d]

end OggCES.J0.DyadicCharacter

