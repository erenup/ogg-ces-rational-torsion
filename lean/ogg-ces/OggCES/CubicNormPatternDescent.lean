import OggCES.DeepCubicTowerPattern
import OggCES.ParabolicNormDescent

/-! # The cubic Euler pattern under norm descent at arbitrary level -/

noncomputable section
namespace OggCES.J0.ParabolicNorm
open IntegralFourier CubicCharacter CongruenceFourier FourierDivisor PadicDisc LargePrime TernaryUnits

/-- At every level rM with cubic-invertible projection degree, a supported
pattern descends to a rational function on X₀(M) with triple open divisor.
If 9 divides rM the upper residual factor is a rational unit times a cube. -/
theorem descend_cubic_pattern {M r : ℕ} (mp : 0<M) (hr : r.Prime) (cop : (indexAt M r).Coprime 3)
    (f : Functions (r*M)) (allowed : Allowed (openDivisor (Nat.mul_pos hr.pos mp).ne') 3 f)
    (supp : ∀ n>0, ¬r ∣ n → rationalFourierPattern 3 (r*M) f n = 0) :
    let δ : Functions M →+ Functions (r*M) :=
      (Units.map (degeneracy hr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
    ∃ v : Functions M, Allowed (openDivisor mp.ne') 3 v ∧
      (∀ n, rationalFourierPattern 3 M v n = rationalFourierPattern 3 (r*M) f (n*r)) ∧
      (9 ∣ r*M → Splits (openDivisor (Nat.mul_pos hr.pos mp).ne') 3 (f-δ v)) := by
  let δ : Functions M →+ Functions (r*M) :=
    (Units.map (degeneracy hr.ne_zero (dvd_refl (r*M))).toMonoidHom).toAdditive
  obtain ⟨v,hv,root⟩ := descend_supported mp hr cop f allowed supp
  let g := f-δ v
  have dv : (δ v).toMul.val = degeneracy hr.ne_zero (dvd_refl (r*M)) v.toMul.val := rfl
  have gr : ∃ y : tower, y^3 = fieldEmbedding (r*M) g.toMul.val := by
    simpa only [g,toMul_sub,Units.val_div_eq_div_val,dv] using root
  have pos := Nat.mul_pos hr.pos mp
  have zero : rationalFourierPattern 3 (r*M) g = 0 := by
    by_cases nine : 9 ∣ r*M
    · exact (tower_cube_at_nine pos nine g gr).2
    · exact tower_cube_pattern pos nine g gr
  refine ⟨v,hv,?_,fun nine ↦ (tower_cube_at_nine pos nine g gr).1⟩
  intro n
  have e := congrFun zero (n*r)
  change rationalFourierPattern 3 (r*M) (f-δ v) (n*r) = 0 at e
  rw [map_sub,Pi.sub_apply,pattern_of_dilation 3 hr.ne_zero (dvd_refl (r*M)) v (δ v) dv] at e
  have eqn : rationalFourierPattern 3 (r*M) f (n*r) - rationalFourierPattern 3 M v n = 0 := by
    simpa only [patternB,if_pos (dvd_mul_left r n),Nat.mul_div_cancel n hr.pos] using e
  exact (sub_eq_zero.mp eqn).symm

end OggCES.J0.ParabolicNorm
