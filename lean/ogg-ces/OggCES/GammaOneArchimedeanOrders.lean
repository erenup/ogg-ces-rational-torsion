import OggCES.GammaOneFourierPlaceOrders
import OggCES.GammaOneNormOrders
import OggCES.TateJLevelGerms

/-! # Geometric open-divisor divisibility implies interior divisibility on X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve CongruenceSubgroup OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open WeakOrbit UpperHalfPlane
open scoped MatrixGroups Topology

theorem towerEmbedding_rationalCoordinate (N : ℕ) [NeZero N] :
    (towerEmbedding N (rationalCoordinate N)).val = jValue := by
  apply Subtype.ext
  rw [towerEmbedding_val]
  change laurentAt one_pos (FourierBaseChange.coefficients ℂ (jqModC ℚ)) = _
  rw [UpstreamModular.j_eq]
  change laurentAt one_pos (FourierBaseChange.coefficients ℂ (JFourier.asLaurent ℚ IntegralFourier.j)) = _
  rw [FourierBaseChange.coefficients_asLaurent]
  simpa only [jAtWidth, IntegralFourier.substitute_one] using laurentAt_j one_pos

/-- An open divisor divisible on the actual geometric curve has divisible order at every
upper-half-plane point. No restriction on the level or the exponent is required. -/
theorem interior_orders_of_geometric (N n : ℕ) [NeZero N] (f : x1FunctionField N)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      (n : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f)) :
    Dilation.InteriorOrdersDivisible N n f := by
  intro z
  let : CharZero (DiscCenter.germs (z : ℂ)) := charZero_of_injective_ringHom
    (f := TateLevel.constants ℂ (z : ℂ)) (TateLevel.constants ℂ (z : ℂ)).injective
  let e : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let c := (TateLevel.constants ℂ (z : ℂ)).comp e.toRingHom
  let i := (interiorGerm z).comp ((slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N))
  apply dvd_order_at_realization N c i (DiscCenter.germValuation (z : ℂ)) _ _ orders
  · intro a
    change DiscCenter.expNegOrder (meromorphicOrderAt (fun _ : ℂ ↦ e a) (z : ℂ)) ≤ 1
    exact (DiscCenter.expNegOrder_anti
      (analyticAt_const (v := e a) (x := (z : ℂ))).meromorphicOrderAt_nonneg).trans_eq rfl
  · change towerValuation z (towerEmbedding N (rationalCoordinate N)).val ≤ 1
    rw [towerEmbedding_rationalCoordinate, towerValuation_generator]
    have hol := (UpperHalfPlane.mdifferentiable_iff.mp
      (analyticJ_holomorphic.comp (dilate_mdifferentiable 1 one_pos))).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    exact (DiscCenter.expNegOrder_anti hol.meromorphicOrderAt_nonneg).trans_eq rfl

end OggCES.J1.Cuspidal
