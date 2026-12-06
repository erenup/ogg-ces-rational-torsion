import OggCES.CubicInteriorOrders
import OggCES.EtaPairCoordinates

/-! # The width-one order of a rational eta quotient with integral leading exponent -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier IntegralFourier FourierDivisor PowerSeries TraceCongruence
  UpperHalfPlane ModularForm CongruenceSubgroup Function
open scoped MatrixGroups Manifold

theorem integral_fraction_order (b : ℤ) (u : (PowerSeries ℤ)ˣ) (u0 : constantCoeff u.val = 1) :
    (JFourier.asLaurent ℂ (RationalUnit.integralFraction b u)).order = b := by
  let S := u.val.map (Int.castRingHom ℂ)
  have c : S.coeff 0 = 1 := by simp [S,coeff_zero_eq_constantCoeff_apply,u0]
  change (classicalLaurent (specialize ℂ _)).order = _
  rw [RationalUnit.specialized,classicalLaurent_germ,map_one,one_mul]
  let x := PadicDisc.pack b S
  change x.order = b
  have lead : x.coeff b ≠ 0 := by
    simpa [x,PadicDisc.pack,HahnSeries.coeff_single_mul,PowerSeries.coeff_coe] using (show S.coeff 0 ≠ 0 from c ▸ one_ne_zero)
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero lead)
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero lead)).mpr ?_)
  intro i hi
  simp [x,PadicDisc.pack,HahnSeries.coeff_single_mul,PowerSeries.coeff_coe,show i-b < 0 by omega]

/-- Lift an invariant eta quotient to the rational curve, retaining its analytic
representative, its vanishing divisor on the open curve and its exact order at infinity. -/
theorem eta_unit_with_order {N : ℕ} (np : 0 < N) (r : ℕ → ℤ) (b : ℤ)
    (ord : ∑ k ∈ N.divisors, (k:ℤ)*r k = 24*b)
    (inv : ∀ g ∈ Gamma0 N, ∀ z : ℍ, etaProduct N r (g • z) = etaProduct N r z)
    (mer : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm N (etaProduct N r) g) 0) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (etaProduct N r) ∧ openDivisor np.ne' f = 0 ∧ cuspOrder f = b := by
  obtain ⟨u,u0,series⟩ := normalizedEtaProduct_qExpansion_integral N r b ord
  have values (z : ℍ) : normalizedEtaProduct N r b z = etaUnitAtZero N r (Periodic.qParam 1 z) := by
    rw [normalizedEtaProduct,etaProduct_eq_leading_mul_unit N r b ord]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))
  have an := (analyticAt_etaUnitAtZero N r).congr (normalizedEtaProduct_germ_of_values N r b values).symm
  obtain ⟨f,rep,eqn⟩ := RationalUnit.lift np b u (etaProduct_holomorphic N r) inv mer u0 an series
  refine ⟨f,rep,RationalUnit.open_divisor_eq_zero np rep (etaProduct_holomorphic N r) (etaProduct_ne_zero N r),?_⟩
  rw [cuspOrder,eqn,integral_fraction_order b u u0]

end OggCES.J0.CubicDescent
