import OggCES.GammaOneLevelPrimeSupportedRoot
import OggCES.GammaOneDilationPullback

/-! # Transporting the translation radical from p² to p -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open OggCES.J0 CongruenceFourier OggCES.J1.Dilation UpperHalfPlane Function

/-- On a dilated function, translation by 1/p² is dilation of the translate
by 1/p. All equalities are in the full arithmetic congruence tower. -/
theorem square_shift_dilation {p : ℕ} (hp : 0<p) (x : tower) :
    rationalShift (Nat.mul_pos hp hp) (towerMultiply hp x) = towerMultiply hp (rationalShift hp x) := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [towerMultiply_generator,rationalShift_generator,rationalShift_generator,towerMultiply_generator]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  change (i.multiply hp).f (((p*p : ℕ) : ℝ)⁻¹ +ᵥ z) = _
  rw [TowerGenerator.multiply_function,TowerGenerator.multiply_function]
  change i.f (dilatePoint p hp (((p*p : ℕ) : ℝ)⁻¹ +ᵥ z)) = i.f ((p : ℝ)⁻¹ +ᵥ dilatePoint p hp z)
  apply congrArg i.f
  apply UpperHalfPlane.ext
  change (p : ℂ)*((((p*p : ℕ) : ℝ)⁻¹ +ᵥ z : ℍ) : ℂ) =
    (((p : ℝ)⁻¹ +ᵥ dilatePoint p hp z : ℍ) : ℂ)
  rw [coe_vadd,coe_vadd]
  change (p : ℂ)*(((((p*p : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)+z) = (((p : ℝ)⁻¹ : ℝ) : ℂ)+(p : ℂ)*z
  push_cast
  have nz : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp [nz]

/-- A p-th root of the translated quotient of y, where yᵖ=x(pz), gives
a p²-th root of the translated quotient of x in the original coordinate. -/
theorem translated_level_square_of_high_root {p : ℕ} (hp : 0<p) (x y : tower)
    (high : y^p=towerMultiply hp x)
    (root : ∃ v : tower, v^p=rationalShift (Nat.mul_pos hp hp) y/y) :
    ∃ v : tower, v^(p^2)=rationalShift hp x/x := by
  obtain ⟨v,eqn⟩ := root
  refine ⟨towerDivide hp v,?_⟩
  apply (towerMultiply hp).injective
  rw [map_pow,towerMultiply_divide,map_div₀,← square_shift_dilation hp x,← high,pow_two,pow_mul,
    eqn,div_pow,map_pow]

end OggCES.J1.PrincipalCharacter

