import OggCES.CubicCuspNormalization
import OggCES.InteriorReflectOrders
import OggCES.CDTOrbitDenominators

/-! # Cusp orders and upper-half-plane orders in cyclic descent -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier FourierDivisor UpperHalfPlane WithZero
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

/-- The order in the width-one q-expansion at the rational cusp ∞. -/
def cuspOrder {N : ℕ} (f : Functions N) : ℤ := (JFourier.asLaurent ℂ f.toMul.val.val).order

theorem embedding_order {N : ℕ} (f : Functions N) :
    (fieldEmbedding N f.toMul.val).val.order=(cuspOrder f:ℚ) := by
  let F := JFourier.asLaurent ℂ f.toMul.val.val
  let E := laurentAt one_pos F
  change ((rationalFixedEmbedding N f.toMul.val).val).val.order=(F.order:ℚ)
  rw [rationalFixedEmbedding_val]
  have nf : f.toMul.val.val ≠ 0 := fun e ↦ f.toMul.ne_zero (Subtype.ext e)
  have nz : F ≠ 0 := (map_ne_zero _).mpr nf
  have ne : E ≠ 0 := (map_ne_zero _).mpr nz
  have at_int (i : ℤ) : E.coeff (i:ℚ)=F.coeff i := by
    simpa only [Nat.cast_one,div_one] using CDT.WeakFields.laurentAt_coeff_at one_pos F i
  have first : E.coeff (F.order:ℚ) ≠ 0 := (at_int F.order) ▸ (HahnSeries.coeff_order_eq_zero.not.mpr nz)
  have last := HahnSeries.coeff_order_eq_zero.not.mpr ne
  have inside : ∃ i : ℤ, (i:ℚ)=E.order := by
    by_contra! none
    apply last
    exact CDT.WeakFields.laurentAt_coeff_off one_pos F (by simpa only [Nat.cast_one,div_one] using none)
  obtain ⟨i,hi⟩ := inside
  have low : F.coeff i≠0 := by rw [← at_int,hi]; exact last
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero first)
  change (F.order:ℚ)≤E.order
  rw [← hi]
  exact_mod_cast HahnSeries.order_le_of_coeff_ne_zero low

/-- The paper's divisibility condition at every point of the upper half-plane. -/
def InteriorMultiple {N : ℕ} (n : ℕ) (f : Functions N) : Prop :=
  ∀ z : ℍ, (n:ℤ) ∣ -log (towerValuation z (fieldEmbedding N f.toMul.val))

theorem interior_of_open {N n : ℕ} (np : 0<N) (f : Functions N)
    (allowed : LargePrime.Allowed (openDivisor np.ne') n f) : InteriorMultiple n f := by
  intro z
  change (n:ℤ) ∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val)
  rw [towerValuation_rational np]
  exact DiscCenter.dvd_order_of_affine_divisor _ (ComplexFourier.interior_bounded np z)
    (function np.ne' f.toMul.val) n ((openDivisor_multiple_iff _ f n).mp allowed)

theorem lower_interior {M r n : ℕ} (hr : 0<r) (f : Functions (r*M)) (v : Functions M) (b : tower)
    (nb : b≠0) (eqn : towerDivide hr (fieldEmbedding (r*M) f.toMul.val)=fieldEmbedding M v.toMul.val*b^n)
    (inside : InteriorMultiple n f) : InteriorMultiple n v := by
  intro z
  have e := inside (dividePoint hr z)
  rw [← towerValuation_divide hr,eqn,map_mul,map_pow,
    log_mul ((map_ne_zero _).mpr ((map_ne_zero _).mpr v.toMul.ne_zero)) (pow_ne_zero _ ((map_ne_zero _).mpr nb)),
    log_pow,nsmul_eq_mul] at e
  obtain ⟨k,hk⟩ := e
  exact ⟨k+log (towerValuation z b),by linarith only [hk]⟩

end OggCES.J0.CubicDescent
