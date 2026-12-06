import OggCES.DyadicRationalEigenfunction
import OggCES.DyadicEtaDilation

/-! # Removing the elliptic factor using an inert divisor of the odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane ModularForm CongruenceSubgroup CongruenceFourier IntegralFourier FourierDivisor CubicCharacter

theorem etaAtDivisor_square_character {N p : ℕ} [NeZero p] (odd : Odd N) (lev : p ∣ N)
    (inert : (p:ZMod 4) = -1) (g : Gamma0 N) :
    (etaCubeJacobiCharacter p (gammaAtDivisor lev g) : ℂ)^2 = (signCharacter ℂ g.val : ℂ) := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  have cube : cubeEta p (g.val • z) =
      (etaCubeJacobiCharacter p (gammaAtDivisor lev g):ℂ)*cubeEta p z :=
    eta_cube_jacobi_transformation (odd.of_dvd_nat lev) (gammaAtDivisor lev g) z
  have six (v : ℍ) : cubeEta p v ^ 2 = (eta v/eta ((p:ℂ)*v))^6 := by
    rw [cubeEta,← pow_mul]
    rfl
  have sq : cubeEta p (g.val • z)^2 = (signCharacter ℂ g.val:ℂ)*cubeEta p z^2 := by
    rw [six,six]
    exact eta_ratio_six_sign (NeZero.pos p) inert (gammaAtDivisor lev g).property z
  rw [cube,mul_pow] at sq
  exact mul_right_cancel₀ (pow_ne_zero _ (cubeEta_ne_zero (NeZero.pos p) z)) sq

/-- The quotient γ₃/εₚ² is a rational function on X₀(N) whenever
p divides N and is three modulo four. -/
theorem gammaThree_over_eta_square {N p : ℕ} (np : 0 < N) (odd : Odd N) (lev : p ∣ N)
    (inert : (p:ZMod 4) = -1) :
    ∃ f : Functions N, fieldEmbedding N f.toMul.val = gammaThreeTower / (etaAtDivisor np odd lev).value^2 := by
  let : NeZero p := ⟨(Nat.pos_of_dvd_of_pos lev np).ne'⟩
  let e := (etaAtDivisor np odd lev).value
  have ne : e≠0 := by simpa only [characterRepresentative,pow_zero,one_mul] using characterRepresentative_nonzero np odd lev 0
  let χ := (signCharacter ℂ).comp (Gamma0 N).subtype
  apply rational_eigenquotient np gammaThreeTower_nonzero (pow_ne_zero 2 ne) χ gammaThreeTower_rational
  · intro σ
    change coefficientEquiv σ (e.val^2) = e.val^2
    rw [map_pow,show coefficientEquiv σ e.val=e.val from twistGenerator_fixed np odd _ _ σ]
  · intro g
    rw [gammaThreeTower_transform,Subfield.coe_mul]
    congr 1
    change (-1:PuiseuxAmbient)^(quarticExponent g.val).val = HahnSeries.C ((-1:ℂ)^(quarticExponent g.val).val)
    rw [map_pow,map_neg,map_one]
  · intro g
    rw [map_pow]
    change (modularSlash g.val e).val^2 = HahnSeries.C (signCharacter ℂ g.val:ℂ)*e.val^2
    rw [show (modularSlash g.val e).val = _ from etaAtDivisor_slash np odd lev g,mul_pow,
      ← map_pow,etaAtDivisor_square_character odd lev inert g]

end OggCES.J0.DyadicCharacter

