import OggCES.CubicTowerScalars
import OggCES.CubicCongruenceCoordinates
import OggCES.UnramifiedCubicCongruence

/-! # The Kummer character of a root in the actual congruence tower

Rationality of the cube makes the conjugate root a scalar multiple of
the root. Full-tower reflection then inverts the geometric character.
No arithmetic covariance or finite-level character is assumed. -/

noncomputable section
namespace OggCES.J0.CubicCharacter

open CongruenceFourier CongruenceSubgroup
open scoped MatrixGroups

private theorem scalar_of_fixed_cube {x : tower} (nx : x ≠ 0) (s : tower ≃+* tower)
    (fixed : s (x^3) = x^3) : ∃ u : MuThree, s x = towerScalar u * x := by
  have power : (s x / x)^3 = 1 := by rw [div_pow, ← map_pow, fixed, div_self (pow_ne_zero _ nx)]
  obtain ⟨u, eqn, _⟩ := existsUnique_towerScalar power
  exact ⟨u, by rw [eqn, div_mul_cancel₀ _ nx]⟩

/-- The cubic multiplier of a nonzero congruence root of a rational
Γ₀(N)-function has a principal period and is inverted by reflection. -/
theorem cubic_tower_character {N : ℕ} (x : tower) (nx : x ≠ 0) (f : IntegralFourier.jField N)
    (power : x^3 = (rationalFixedEmbedding N f).val) :
    ∃ (χ : Gamma0 N →* MuThree) (m : ℕ+), CongruenceAt m χ ∧
      χ.comp (reflectGammaZero N) = χ⁻¹ ∧
      ∀ g : Gamma0 N, modularSlash g.val x = towerScalar (χ g) * x := by
  have geo : x^3 ∈ slashFixed (Gamma0 N) := power.symm ▸ (rationalFixedEmbedding N f).property
  choose rot law using fun g : Gamma0 N ↦ scalar_of_fixed_cube nx (modularSlash g.val) (geo g.val g.property)
  let χ : Gamma0 N →* MuThree := {
    toFun := rot
    map_one' := by
      apply towerScalar_injective
      apply mul_right_cancel₀ nx
      rw [map_one, one_mul, ← law, Subgroup.coe_one, modularSlash_one]
    map_mul' := fun g h ↦ by
      apply towerScalar_injective
      apply mul_right_cancel₀ nx
      rw [← law, Subgroup.coe_mul, modularSlash_mul, law g, map_mul, slash_towerScalar,
        law h, map_mul, mul_assoc] }
  obtain ⟨m, hm⟩ := exists_principal_fixed x
  refine ⟨χ,m,?_,?_,law⟩
  · intro g hg
    apply towerScalar_injective
    apply mul_right_cancel₀ nx
    change towerScalar (rot g) * x = towerScalar 1 * x
    rw [← law, hm g.val hg, map_one, one_mul]
  · obtain ⟨u, hu⟩ := scalar_of_fixed_cube nx towerConjugation
      (by rw [power,conjugate_rational])
    ext g : 1
    have rel := modularSlash_reflection g.val x
    change modularSlash g.val (towerConjugation x) =
      towerConjugation (modularSlash (reflectGammaZero N g).val x) at rel
    rw [hu,map_mul,slash_towerScalar,law g,law (reflectGammaZero N g),
      map_mul,conjugate_towerScalar,hu] at rel
    have e : towerScalar (rot g) = towerScalar (rot (reflectGammaZero N g))⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (towerScalar_ne_zero u) nx)
      exact (mul_left_comm _ _ _).trans rel
    have result := congrArg Inv.inv (towerScalar_injective e)
    exact (result.trans (inv_inv _)).symm

/-- When 3 does not divide N, a power of the j-root character gives
the complete slash law of the given tower element. -/
theorem unramified_tower_multiplier {N : ℕ} (cop : ¬3 ∣ N) (x : tower) (nx : x ≠ 0)
    (f : IntegralFourier.jField N) (power : x^3 = (rationalFixedEmbedding N f).val) :
    ∃ k : ZMod 3, ∀ g : Gamma0 N, modularSlash g.val x =
      towerScalar ((thetaTwo g.val)^k.val) * x := by
  obtain ⟨χ,m,period,odd,law⟩ := cubic_tower_character x nx f power
  obtain ⟨k,hk⟩ := unramified_thetaTwo_power cop m.property χ period odd
  exact ⟨k, fun g ↦ by rw [law,hk]; rfl⟩

/-- At every composite positive level divisible by 3 the two parabolic
values describe the complete slash law of the tower root. -/
theorem ramified_tower_multiplier {N : ℕ} (pos : 0 < N) (three : 3 ∣ N) (x : tower) (nx : x ≠ 0)
    (f : IntegralFourier.jField N) (power : x^3 = (rationalFixedEmbedding N f).val) :
    ∃ u v : MuThree, ∀ g : Gamma0 N, modularSlash g.val x =
      towerScalar (u^(upperCharacter N g).toAdd.val * v^(lowerCharacter pos three g).toAdd.val) * x := by
  obtain ⟨χ,m,period,odd,law⟩ := cubic_tower_character x nx f power
  exact ⟨χ (translation N),χ (lowerGenerator N),fun g ↦ by
    rw [law, ramified_character_formula pos three m.property χ period odd g]⟩

end OggCES.J0.CubicCharacter
