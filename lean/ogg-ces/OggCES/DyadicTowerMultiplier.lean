import OggCES.DyadicTowerSign
import OggCES.PrimePowerTowerGalois
import OggCES.CubicCongruenceElimination
import OggCES.OrdinaryTowerRoot
import OggCES.CDTIntegerTheorem
import OggCES.DeepCubicTowerPattern

/-! # Quadratic Kummer characters in the full congruence tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier CubicCharacter FourierDivisor PadicDisc LargePrime
open scoped MatrixGroups

/-- Integer CDT gives a square root in the actual tower for a rational
function with even open divisor and vanishing mod-two Euler exponent pattern. -/
theorem tower_square_of_zero_pattern {N : ℕ} (np : 0<N) (f : Functions N)
    (div : Allowed (openDivisor np.ne') 2 f) (zero : rationalFourierPattern 2 N f = 0) :
    ∃ x : tower, x^2 = fieldEmbedding N f.toMul.val :=
  ordinary_tower_root_of_integerCDT CDT.WeakFields.integerCDT np f.toMul.val
    (fun h ↦ f.toMul.ne_zero (Subtype.ext h)) ((openDivisor_multiple_iff np.ne' f 2).mp div) zero

/-- The slash ratios of a square root define a quadratic congruence character.
Its values are ±1 and the central negative identity acts trivially. -/
theorem quadratic_tower_character {N : ℕ} {x : tower} (nx : x ≠ 0) (f : jField N)
    (power : x^2 = fieldEmbedding N f) :
    ∃ (χ : Gamma0 N →* towerˣ) (m : ℕ+), CongruenceAt m χ ∧
      (∀ g, χ g = 1 ∨ χ g = -1) ∧ (∀ g : Gamma0 N, g.val = -1 → χ g = 1) ∧
      ∀ g : Gamma0 N, modularSlash g.val x = (χ g:tower)*x := by
  let ratio (g : Gamma0 N) : towerˣ := Units.mk0 (modularSlash g.val x/x)
    (div_ne_zero ((map_ne_zero _).mpr nx) nx)
  have law (g : Gamma0 N) : modularSlash g.val x = (ratio g:tower)*x :=
    (div_mul_cancel₀ _ nx).symm
  have values (g : Gamma0 N) : ratio g = 1 ∨ ratio g = -1 := by
    have fixed : modularSlash g.val (x^2) = x^2 := power.symm ▸ (rationalFixedEmbedding N f).property g.val g.property
    have sq : ((ratio g:tower))^2 = 1 := by
      change (modularSlash g.val x / x)^2 = _
      rw [div_pow,← map_pow,fixed,div_self (pow_ne_zero _ nx)]
    exact (sq_eq_one_iff.mp sq).imp Units.ext Units.ext
  have rat (g h : Gamma0 N) : modularSlash h.val (ratio g:tower) = (ratio g:tower) := by
    rcases values g with e | e <;> rw [e] <;> simp
  let χ : Gamma0 N →* towerˣ := {
    toFun := ratio
    map_one' := by
      apply Units.ext
      apply mul_right_cancel₀ nx
      rw [← law,Subgroup.coe_one,modularSlash_one,Units.val_one,one_mul]
    map_mul' := fun g h ↦ by
      apply Units.ext
      apply mul_right_cancel₀ nx
      rw [← law,Subgroup.coe_mul,modularSlash_mul,law g,map_mul,rat,law h,Units.val_mul,mul_assoc] }
  obtain ⟨m,hm⟩ := exists_principal_fixed x
  refine ⟨χ,m,?_,values,?_,law⟩
  · intro g hg
    apply Units.ext
    apply mul_right_cancel₀ nx
    change (ratio g:tower)*x = 1*x
    rw [← law,hm g.val hg,one_mul]
  · intro g hg
    apply Units.ext
    apply mul_right_cancel₀ nx
    change (ratio g:tower)*x = 1*x
    rw [← law,hg,modularSlash_negative_identity,one_mul]

end OggCES.J0.DyadicCharacter

