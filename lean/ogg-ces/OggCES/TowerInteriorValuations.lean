import OggCES.InteriorPolynomialOrder
import OggCES.TowerDivideCoordinate

/-! The actual archimedean place on the congruence field is compatible
with modular translations and with the lower-coordinate dilation. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function Filter UpperHalfPlane
open scoped MatrixGroups Topology

def towerValuation (z : ℍ) := (DiscCenter.germValuation (z:ℂ)).comap (interiorGerm z)

theorem towerValuation_generator (i : TowerGenerator) (z : ℍ) :
    towerValuation z i.value = DiscCenter.expNegOrder (AnalyticPoles.order i.f z) := by
  change DiscCenter.germValuation _ (interiorGerm _ _) = _
  rw [interiorGerm_generator]
  rfl

theorem towerValuation_slash (x : tower) (g : SL(2,ℤ)) (z : ℍ) :
    towerValuation z (modularSlash g x) = towerValuation (g • z) x := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [modularSlash_value,towerValuation_generator,towerValuation_generator]
  exact congrArg DiscCenter.expNegOrder (AnalyticPoles.slash_order i.f g z)

theorem towerValuation_divide {r : ℕ} (hr : 0 < r) (x : tower) (z : ℍ) :
    towerValuation z (towerDivide hr x) = towerValuation (dividePoint hr z) x := by
  obtain ⟨i,rfl⟩ := TowerGenerator.value_surjective x
  rw [towerDivide_generator,towerValuation_generator,towerValuation_generator]
  apply congrArg DiscCenter.expNegOrder
  have eqn : (i.divide hr).f ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (i.f ∘ ofComplex) ∘ (fun q : ℂ ↦ q/r) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with v hv
    have hv' : 0 < (v/(r:ℂ)).im := (dividePoint hr ⟨v,hv⟩).im_pos
    change i.f (dividePoint hr (ofComplex v)) = i.f (ofComplex (v/r))
    apply congrArg i.f
    apply UpperHalfPlane.ext
    simp [dividePoint,ofComplex_apply_of_im_pos hv,ofComplex_apply_of_im_pos hv']
  change meromorphicOrderAt _ (z:ℂ) = _
  rw [meromorphicOrderAt_congr eqn,meromorphicOrderAt_comp_of_deriv_ne_zero
    (g := fun q : ℂ ↦ q/r) (analyticAt_id.div_const) (by simp [deriv_div_const,hr.ne'])]
  rfl

theorem towerValuation_rational {N : ℕ} (hn : 0 < N) (x : IntegralFourier.jField N) (z : ℍ) :
    towerValuation z (rationalFixedEmbedding N x).val =
      ComplexFourier.interiorValuation hn z (FourierDivisor.functionHom hn.ne' x) := by
  exact congrArg (DiscCenter.germValuation (z:ℂ)) (interiorGerm_rational hn z x)

end OggCES.J0.CongruenceFourier
