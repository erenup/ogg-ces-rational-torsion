import OggCES.CubicRationalFactors
import OggCES.RationalUnitRepresentative

/-! # The two rational eta factors have divisor supported at the cusps -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open IntegralFourier FourierDivisor CongruenceFourier UpperHalfPlane WithZero ModularForm
open scoped Manifold

private theorem unit_of_generator_cube {N : ℕ} (pos : 0 < N) (f : jField N) (i : TowerGenerator)
    (eqn : fieldEmbedding N f = i.value^3) (nz : i.value ≠ 0) (hol : MDiff i.f) (nv : ∀ z, i.f z ≠ 0) :
    ∃ u : Functions N, u.toMul.val = f ∧ openDivisor pos.ne' u = 0 := by
  have nf : f ≠ 0 := fun z ↦ pow_ne_zero 3 nz (eqn.symm.trans (by rw [z,map_zero]))
  let u : Functions N := Additive.ofMul (Units.mk0 f nf)
  refine ⟨u,rfl,?_⟩
  ext v
  obtain ⟨z,m,hm,_,scale⟩ := OpenPlace.closed_point_lift pos v
  have loc := scale (FourierDivisor.function pos.ne' f)
  have analytic := (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have ord : meromorphicOrderAt (i.f ∘ ofComplex) (z:ℂ) = 0 := by
    rw [analytic.meromorphicOrderAt_eq,analytic.analyticOrderAt_eq_zero.mpr (by simpa using nv z)]
    rfl
  have valOne : DiscCenter.germValuation (z:ℂ) (interiorGerm z i.value) = 1 := by
    rw [interiorGerm_generator]
    change DiscCenter.expNegOrder (meromorphicOrderAt (i.f ∘ ofComplex) (z:ℂ)) = 1
    rw [ord,← WithTop.coe_zero,DiscCenter.expNegOrder_coe,neg_zero,exp_zero]
  have one : ComplexFourier.interiorValuation pos z (FourierDivisor.function pos.ne' f) = 1 := by
    change DiscCenter.germValuation (z:ℂ) (ComplexFourier.rationalRealization pos z
      (FourierDivisor.functionHom pos.ne' f)) = 1
    rw [← interiorGerm_rational pos z f]
    change DiscCenter.germValuation (z:ℂ) (interiorGerm z (fieldEmbedding N f)) = 1
    rw [eqn,map_pow,map_pow,valOne,one_pow]
  rw [one,log_one,neg_zero,eq_comm,mul_eq_zero] at loc
  exact loc.resolve_left hm.ne'

private def etaWeights (d : ℕ) : ℤ := if d = 1 then 4 else -4

private theorem eta_product : etaQuotient = etaProduct 3 etaWeights := by
  funext z
  norm_num [etaQuotient,etaProduct,show (3:ℕ).divisors = {1,3} by decide,etaWeights,div_pow,div_eq_mul_inv,mul_pow]

private theorem eta_hol : MDiff etaGenerator.f := by
  change MDiff etaQuotient
  rw [eta_product]
  exact etaProduct_holomorphic 3 etaWeights

private theorem eta_nonvanishing : ∀ z, etaGenerator.f z ≠ 0 := by
  change ∀ z, etaQuotient z ≠ 0
  rw [eta_product]
  exact etaProduct_ne_zero 3 etaWeights

theorem rationalEtaCube_modular_unit {N : ℕ} (pos : 0 < N) (lev : 3 ∣ N) :
    ∃ u : Functions N, u.toMul.val = rationalEtaCube pos lev ∧ openDivisor pos.ne' u = 0 :=
  unit_of_generator_cube pos _ etaGenerator (embedding_etaCube pos lev) etaGenerator_ne_zero eta_hol eta_nonvanishing

theorem dilatedEtaCube_modular_unit {N s : ℕ} (pos : 0 < N) (sp : 0 < s) (lev : s*3 ∣ N) :
    ∃ u : Functions N, u.toMul.val = dilatedEtaCube sp lev ∧ openDivisor pos.ne' u = 0 := by
  apply unit_of_generator_cube pos _ (etaGenerator.multiply sp)
  · rw [← towerMultiply_generator,embedding_dilatedEtaCube]
  · rw [← towerMultiply_generator]
    exact (map_ne_zero _).mpr etaGenerator_ne_zero
  · rw [TowerGenerator.multiply_function]
    exact eta_hol.comp (dilate_mdifferentiable s sp)
  · rw [TowerGenerator.multiply_function]
    exact fun z ↦ eta_nonvanishing (dilatePoint s sp z)

end OggCES.J0.CubicCharacter
