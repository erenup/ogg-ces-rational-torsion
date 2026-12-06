import OggCES.GammaOnePlaceOrders
import OggCES.LaurentAlgebraicBaseRealization
import OggCES.UpstreamModularFunctionField

/-! # Transport of open-divisor orders to characteristic-zero realizations of X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve OggCES.J0 OggCES.J1.Fourier CongruenceSubgroup WithZero

/-- The rational j-function on X₁, in its original Fourier parameter. -/
def rationalCoordinate (N : ℕ) : x1FunctionField N :=
  ⟨jqModC ℚ, intFormRatiosC_subset ℚ _ (jqModC_mem_intFormRatiosC ℚ (Gamma1 N))⟩

theorem rationalCoordinate_geometric (N : ℕ) [NeZero N] :
    rationalFunctionHom (x1FunctionField N) (rationalCoordinate N) = geometricJ N := by
  apply Subtype.ext
  exact map_jqModC (algebraMap ℚ (AlgebraicClosure ℚ))

theorem fraction_rationalCoordinate (N : ℕ) :
    Fourier.fraction N (rationalCoordinate N) = IntegralFourier.j := by
  apply (JFourier.asLaurent ℚ).injective
  rw [Fourier.fraction_spec]
  exact UpstreamModular.j_eq ℚ

/-- An embedding of the rational field and a valuation in a second field suffice: the Fourier
base change over the algebraic constants extends the embedding to the geometric curve. -/
theorem dvd_order_at_realization (N : ℕ) [NeZero N] {E : Type*} [Field E] [CharZero E]
    (c : AlgebraicClosure ℚ →+* E) (i : x1FunctionField N →+* E) (w : Valuation E ℤᵐ⁰)
    (constants : ∀ a, w (c a) ≤ 1) (bounded : w (i (rationalCoordinate N)) ≤ 1)
    {f : x1FunctionField N} {n : ℤ} (orders : ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → n ∣ v.ord (rationalFunctionHom (x1FunctionField N) f)) :
    n ∣ -log (w (i f)) := by
  let : Algebra (AlgebraicClosure ℚ) E := c.toAlgebra
  obtain ⟨φ, hφ⟩ := exists_baseChange_realization (AlgebraicClosure ℚ) (x1FunctionField N) i
  have rational (x : x1FunctionField N) : φ (rationalFunctionHom (x1FunctionField N) x) = i x := hφ x
  let v := w.comap φ.toRingHom
  have hc (a : AlgebraicClosure ℚ) : v (algebraMap _ _ a) ≤ 1 := by
    change w (φ (algebraMap _ _ a)) ≤ 1
    rw [φ.commutes]
    exact constants a
  have hj : v (geometricJ N) ≤ 1 := by
    rw [← rationalCoordinate_geometric]
    change w (φ (rationalFunctionHom _ _)) ≤ 1
    rwa [rational]
  have bound := dvd_geometric_valuation N v hc hj orders
  change n ∣ -log (w (φ (rationalFunctionHom (x1FunctionField N) f))) at bound
  rwa [rational] at bound

end OggCES.J1.Cuspidal
