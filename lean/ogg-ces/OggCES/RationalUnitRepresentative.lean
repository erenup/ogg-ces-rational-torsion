import OggCES.SupportedPatternInduction
import OggCES.TowerRationalGerms
import OggCES.AnalyticConstancy

/-! Integral Laurent modular units on the actual rational function field.
An interior analytic representative with no zeros contributes zero at every
closed point of the normalized affine curve. -/

section
noncomputable section
namespace OggCES.J0.RationalUnit
open UpperHalfPlane Function Filter PowerSeries ModularForm CongruenceSubgroup CongruenceFourier
  FourierDivisor IntegralFourier WithZero IsDedekindDomain
open scoped MatrixGroups Manifold Topology
set_option maxHeartbeats 2000000

def RepresentsUnit {N : ℕ} (u : Functions N) (H : ℍ→ℂ) : Prop :=
  ∃ i : TowerGenerator, i.f=H ∧ i.value=(rationalFixedEmbedding N u.toMul.val).val

theorem open_divisor_eq_zero {N : ℕ} (hn : 0<N) {u : Functions N} {H : ℍ→ℂ}
    (rep : RepresentsUnit u H) (hol : MDiff H) (nv : ∀ z, H z≠0) : openDivisor hn.ne' u=0 := by
  obtain ⟨i,ri,eqi⟩ := rep
  ext v
  obtain ⟨z,m,hm,_,scale⟩ := OpenPlace.closed_point_lift hn v
  have loc := scale (FourierDivisor.function hn.ne' u.toMul.val)
  have atZ := interiorGerm_rational hn z u.toMul.val
  rw [← eqi,interiorGerm_generator] at atZ
  have analytic := (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have ord : meromorphicOrderAt (i.f ∘ ofComplex) (z:ℂ)=0 := by
    rw [ri,analytic.meromorphicOrderAt_eq,analytic.analyticOrderAt_eq_zero.mpr (by simpa using nv z)]
    rfl
  have one : ComplexFourier.interiorValuation hn z (FourierDivisor.function hn.ne' u.toMul.val)=1 := by
    change DiscCenter.germValuation (z:ℂ) (ComplexFourier.rationalRealization hn z
      (FourierDivisor.functionHom hn.ne' u.toMul.val))=1
    rw [← atZ]
    change DiscCenter.expNegOrder (meromorphicOrderAt (i.f ∘ ofComplex) (z:ℂ)) = 1
    rw [ord,← WithTop.coe_zero,DiscCenter.expNegOrder_coe,neg_zero,exp_zero]
  rw [one,log_one,neg_zero,eq_comm,mul_eq_zero] at loc
  exact loc.resolve_left hm.ne'

theorem generator_value_eq_of_eq {i j : TowerGenerator} (e : i.f=j.f) : i.value=j.value := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  rw [interiorGerm_generator,interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun q ↦ congrFun e (ofComplex q)

theorem slash_fixed {i : TowerGenerator} {N : ℕ}
    (inv : ∀ g∈Gamma0 N, ∀ z : ℍ, i.f (g • z)=i.f z) : i.value ∈ slashFixed (Gamma0 N) := by
  intro g hg
  rw [modularSlash_value]
  apply generator_value_eq_of_eq
  funext z
  simpa [TowerGenerator.slash_f,SL_slash_apply] using inv g hg z

end OggCES.J0.RationalUnit
