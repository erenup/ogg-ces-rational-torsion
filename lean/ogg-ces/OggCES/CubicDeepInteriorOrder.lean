import OggCES.CubicDilatedGamma
import OggCES.CubicDilatedPoint

/-! # Upper-half-plane and normalized closed-point orders at levels divisible by nine -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
open CubicCharacter IntegralFourier FourierDivisor
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- At j(3z)=0 the rational cube root of j(3z) is a simple
local parameter on the upper half-plane. At other points the index of
j(3z) is one or two. -/
theorem lift_scale_prime_to_three {N M : ℕ} (np : 0<N) (mp : 0<M) (three : 3 ∣ M) (level : N=3*M)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (z : ℍ) (m : ℤ) (pos : 0 < m)
    (scale : ∀ x : field ℚ N np.ne', -log (interiorValuation np z x) =
      m * -log (v.valuation (field ℚ N np.ne') x)) : ¬ (3:ℤ) ∣ m := by
  subst N
  let rp : 0<3 := by decide
  let w := dilatePoint 3 rp z
  by_cases zero : analyticJ w = 0
  · obtain ⟨a,_,cube⟩ := dilated_gamma_root mp three
    have coord : function mp.ne' (rationalJ M) = polynomialBase ℚ M mp.ne' X := by
      apply Subtype.ext
      exact (polynomialBase_X ℚ M mp.ne').symm
    have e := congrArg (fun x : jField (3*M) ↦ -log (interiorValuation np z (functionHom np.ne' x))) cube
    change -log (interiorValuation np z (functionHom np.ne' (a^3))) =
      -log (interiorValuation np z (function np.ne' (degeneracy rp.ne' (dvd_refl (3*M)) (rationalJ M)))) at e
    rw [map_pow,map_pow,log_pow,nsmul_eq_mul,
      ← Degeneracy.inclusion_function mp.ne' np.ne' rp.ne' (dvd_refl (3*M)) (rationalJ M),
      valuation_inclusion mp np rp (dvd_refl (3*M)),coord,interior_polynomial_order mp X X_ne_zero separable_X] at e
    change -(↑(3:ℕ)*_) = (if aeval (analyticJ w) X = 0 then (jIndex w : ℤ) else 0) at e
    simp only [aeval_X,zero,if_true,jIndex,Nat.cast_ofNat] at e
    have one : -log (interiorValuation np z (functionHom np.ne' a)) = 1 := by linarith only [e]
    have dv : m ∣ (1:ℤ) := ⟨_,one.symm.trans (scale (functionHom np.ne' a))⟩
    exact fun h ↦ (by decide : ¬(3:ℤ) ∣ 1) (h.trans dv)
  · obtain ⟨_,_,_,dv⟩ := dilated_index_multiple mp np rp (dvd_refl (3*M)) v z m pos scale
    change m ∣ (jIndex w : ℤ) at dv
    intro h
    have bad := h.trans dv
    unfold jIndex at bad
    rw [if_neg zero] at bad
    split_ifs at bad <;> norm_num at bad

/-- The groups A(N) and A′(N) from the paper coincide when 9 ∣ N. -/
theorem open_iff_interior_nine {N : ℕ} (np : 0<N) (nine : 9 ∣ N) (f : Functions N) :
    LargePrime.Allowed (openDivisor np.ne') 3 f ↔ InteriorMultiple 3 f := by
  refine ⟨interior_of_open np f,?_⟩
  obtain ⟨M,rfl⟩ := ((by decide : 3 ∣ 9).trans nine)
  have mp : 0<M := Nat.pos_of_mul_pos_left np
  have three : 3 ∣ M := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) nine
  intro inside
  apply (openDivisor_multiple_iff np.ne' f 3).mpr
  intro v
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have e := inside z
  change (3:ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding (3*M) f.toMul.val).val) at e
  rw [towerValuation_rational np,scale] at e
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp e).resolve_left
    (lift_scale_prime_to_three np mp three rfl v z m pos scale)

end OggCES.J0.CubicDescent
