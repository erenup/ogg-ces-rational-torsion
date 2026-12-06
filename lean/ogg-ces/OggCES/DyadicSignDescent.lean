import OggCES.DyadicTowerMultiplier
import OggCES.OrbitRootNormalization
import OggCES.ZeroPatternRationalDescent

/-! # Rational descent for a square root with the sign multiplier -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open ModularGroup CongruenceFourier CongruenceSubgroup CubicCharacter IntegralFourier FourierDivisor PadicDisc
open scoped MatrixGroups

/-- Removing the explicit full-level-two root leaves a fixed square root.
Dividing by one Fourier coefficient descends it to the rational field. -/
theorem factor_of_sign_multiplier {N : ℕ} (np : 0 < N) (f : Functions N) {x : tower}
    (power : x^2 = fieldEmbedding N f.toMul.val) (k : ℕ)
    (law : ∀ g : Gamma0 N, modularSlash g.val x = (signCharacter tower g.val : tower)^k*x) :
    ∃ (u h : Functions N), openDivisor np.ne' u = 0 ∧
      rationalFourierPattern 2 N u = 0 ∧ f = u + k • jMinus1728 N + 2 • h := by
  let j := (jMinus1728 N).toMul.val
  let a := gammaThreeTower
  have ax : a^2 = fieldEmbedding N j := gammaThreeTower_sq N
  have na : a ≠ 0 := fun e ↦ (map_ne_zero _).mpr (jMinus1728 N).toMul.ne_zero
    (ax.symm.trans (by rw [e]; norm_num))
  have nx : x ≠ 0 := fun e ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [e]; norm_num))
  have fixed : x/a^k ∈ slashFixed (Gamma0 N) := by
    intro g hg
    rw [map_div₀,map_pow,law ⟨g,hg⟩,show modularSlash g a = _ from gammaThreeTower_transform g,
      mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (signCharacter tower g).ne_zero)]
  have corrected : (x/a^k)^2 = fieldEmbedding N (f.toMul.val/j^k) := by
    rw [div_pow,pow_right_comm a k 2,power,ax,map_div₀,map_pow]
  obtain ⟨b,c,nc,hb⟩ := rational_radical_up_to_scalar np (by decide : 0 < 2)
    (x/a^k) (div_ne_zero nx (pow_ne_zero _ na)) fixed _ corrected.symm
  have eqn : f.toMul.val/j^k = (c:jField N)*b^2 := Subtype.ext hb
  have num := (div_eq_iff (pow_ne_zero _ (jMinus1728 N).toMul.ne_zero)).mp eqn
  have nb : b ≠ 0 := by
    intro e
    simp [e] at num
  let cu := Units.mk0 c nc
  let u : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom cu)
  let h : Functions N := Additive.ofMul (Units.mk0 b nb)
  refine ⟨u,h,rational_constant_open_divisor np cu,rational_constant_pattern 2 N cu,?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  change f.toMul.val = (c:jField N)*j^k*b^2
  exact num.trans (by ring)

/-- At level one every congruence-tower square has the rational factorization
with exceptional exponent zero or one, as in the base case of K2. -/
theorem tower_square_level_one (f : Functions 1) {x : tower} (power : x^2 = fieldEmbedding 1 f.toMul.val) :
    ∃ (k : ℕ) (u h : Functions 1), k ≤ 1 ∧ openDivisor one_ne_zero u = 0 ∧
      rationalFourierPattern 2 1 u = 0 ∧ f = u + k • jMinus1728 1 + 2 • h := by
  have nx : x ≠ 0 := fun e ↦ (map_ne_zero _).mpr f.toMul.ne_zero (power.symm.trans (by rw [e]; norm_num))
  obtain ⟨χ,_,_,values,_,law⟩ := quadratic_tower_character nx f.toMul.val power
  let lift : SL(2,ℤ) →* Gamma0 1 := (MonoidHom.id _).codRestrict (Gamma0 1)
    (fun g ↦ Gamma0_mem.mpr (Subsingleton.elim _ _))
  let θ := χ.comp lift
  have cs : θ T = 1 ∨ θ T = -1 := values (lift T)
  have sq : (θ T)^((2:ℕ)^1)=1 := by rcases cs with e | e <;> rw [e] <;> norm_num
  have cls := (dyadic_character_factors θ sq).2
  have char : ∃ k : ℕ, k ≤ 1 ∧ ∀ g : Gamma0 1, (χ g:tower)=(signCharacter tower g.val:tower)^k := by
    rcases cs with e | e
    · refine ⟨0,by decide,fun g ↦ ?_⟩
      have eqn := cls g.val
      change χ g = _ at eqn
      rw [e,one_pow] at eqn
      simp [eqn]
    · refine ⟨1,by decide,fun g ↦ ?_⟩
      have eqn := cls g.val
      change χ g = _ at eqn
      rw [e] at eqn
      rw [pow_one]
      exact congrArg Units.val eqn
  obtain ⟨k,le,hk⟩ := char
  obtain ⟨u,h,du,pu,eqn⟩ := factor_of_sign_multiplier one_pos f power k (fun g ↦ by rw [law,hk])
  exact ⟨k,u,h,le,du,pu,eqn⟩

end OggCES.J0.DyadicCharacter

