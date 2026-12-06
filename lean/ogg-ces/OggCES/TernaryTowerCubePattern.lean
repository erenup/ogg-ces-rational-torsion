import OggCES.CubicEtaZeroPattern
import OggCES.TernaryRealizedFactorization
import OggCES.TernaryJInvariant
import OggCES.SupportedRationalFactor

/-! # Euler patterns of cubic radicals below depth two at three -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open CongruenceFourier IntegralFourier FourierDivisor CubicCharacter PadicDisc

theorem jUnit_pattern {N : ℕ} (pos : 0<N) : rationalFourierPattern 3 N (jUnit N) = 0 := by
  let _ : NeZero N := ⟨pos.ne'⟩
  let e := RationalFourier.fieldEquiv N
  have jx : e (rationalJ N) = (RationalFourier.jInvariantUnit N).val := Subtype.ext RationalFourier.laurent_j
  have eqn : Units.map (RationalFourier.fourierFraction N 3).toMonoidHom (RationalFourier.jInvariantUnit N) =
      ((padic 3).comp (fourier N) (jUnit N)).toMul := by
    apply Units.ext
    change specialize ℤ_[3] ((e.symm (RationalFourier.jInvariantUnit N).val).val) = specialize ℤ_[3] (rationalJ N).val
    rw [← jx,e.symm_apply_apply]
  have pat := (RationalFourier.jInvariant_unitPart_cube N).2
  change Weierstrass.pattern 3 (Additive.ofMul (Units.map (RationalFourier.fourierFraction N 3).toMonoidHom
    (RationalFourier.jInvariantUnit N))) = 0 at pat
  rw [eqn] at pat
  exact pat

private theorem etaFactor_neutral {N : ℕ} (pos : 0<N) :
    ∃ v : Functions N, v.toMul.val = etaFactor N pos ∧ rationalFourierPattern 3 N v = 0 := by
  by_cases lev : 3 ∣ N
  · obtain ⟨v,hv,_⟩ := rationalEtaCube_modular_unit pos lev
    exact ⟨v,by simpa only [etaFactor,dif_pos lev] using hv,etaCube_pattern pos lev v hv⟩
  · exact ⟨0,by change 1 = _; simp [etaFactor,lev],map_zero _⟩

/-- A tower cube at a level not divisible by nine always has zero
Euler pattern. This uses both explicit exceptional rational functions. -/
theorem tower_cube_pattern {N : ℕ} (pos : 0<N) (depth : ¬9 ∣ N) (f : Functions N)
    (root : ∃ x : tower, x^3 = fieldEmbedding N f.toMul.val) : rationalFourierPattern 3 N f=0 := by
  obtain ⟨i,k,c,h,_,nc,nh,fac⟩ := kernel_away_from_nine pos depth f.toMul.val f.toMul.ne_zero root
  obtain ⟨v,hv,pv⟩ := etaFactor_neutral pos
  let C : Functions N := Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom (Units.mk0 c nc))
  let H : Functions N := Additive.ofMul (Units.mk0 h nh)
  have pc : rationalFourierPattern 3 N C =0 := rational_constant_pattern 3 N _
  have eqn : f = C + i.val • v + k.val • jUnit N + 3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change f.toMul.val = (c:jField N)*v.toMul.val^i.val*rationalJ N^k.val*h^3
    rwa [hv]
  rw [eqn,map_add,map_add,map_add,map_nsmul,map_nsmul,map_nsmul,pc,pv,jUnit_pattern pos]
  ext n
  simp [nsmul_eq_mul,show (3:ZMod 3)=0 from by decide]

end OggCES.J0.TernaryUnits
