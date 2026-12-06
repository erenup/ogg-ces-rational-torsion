import OggCES.DiscValuation
import OggCES.WeierstrassUnitPart
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Analytic.Polynomial

/-! # Integral p-adic Fourier fractions as meromorphic germs of the open disk

Weierstrass preparation gives a constant, a nonzero polynomial, and a unit.
The polynomial has finitely many roots. The unit has an inverse which also
converges on the open disk. Hence every nonzero integral series has a
nonzero punctured germ at each point, even when its value there is zero.
-/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open Filter PowerSeries Function
open scoped Topology Polynomial

variable (p : ℕ) [Fact p.Prime]
variable (L : Type*) [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]

def coeffMap : ℤ_[p] →+* L := (algebraMap ℚ_[p] L).comp PadicInt.Coe.ringHom

omit [CompleteSpace L] in
private theorem coeffMap_norm (a : ℤ_[p]) : ‖coeffMap p L a‖ ≤ 1 := by
  rw [coeffMap,RingHom.comp_apply,norm_algebraMap']
  exact a.property

/-- Values of a p-integral formal series on the open disk of a complete
p-adic normed extension. -/
def value (f : Weierstrass.Series p) (q : L) := ∑' n, coeffMap p L (f.coeff n) * q^n

omit [CompleteSpace L] in
private theorem norm_summable (f : Weierstrass.Series p) {q : L} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖coeffMap p L (f.coeff n) * q^n‖ := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg q) hq)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) (coeffMap_norm p L _)

theorem value_analyticAt (f : Weierstrass.Series p) {q : L} (hq : ‖q‖ < 1) : AnalyticAt L (value p L f) q := by
  let S := FormalMultilinearSeries.ofScalars L (fun n ↦ coeffMap p L (f.coeff n))
  have H : HasFPowerSeriesOnBall (value p L f) S 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      apply Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) _
        (summable_geometric_of_lt_one r.coe_nonneg (by simpa using hr))
      intro n
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact mul_le_of_le_one_left (by positivity) (coeffMap_norm p L _)
    · simp
    · intro y hy
      rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hy
      simpa [S,value,mul_comm] using (norm_summable p L f hy).of_norm.hasSum
  apply H.analyticAt_of_mem
  rwa [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]

omit [CompleteSpace L] in
theorem value_C (a : ℤ_[p]) (q : L) : value p L (C a) q = coeffMap p L a := by
  rw [value,tsum_eq_single 0 (fun n h ↦ by simp [coeff_C,h])]
  simp

omit [CompleteSpace L] in
theorem value_X (q : L) : value p L (X : Weierstrass.Series p) q = q := by
  rw [value,tsum_eq_single 1 (fun n h ↦ by simp [coeff_X,h])]
  simp

/-- Evaluation at a point of the open disk is multiplicative. -/
def evalAt (q : L) (hq : ‖q‖ < 1) : Weierstrass.Series p →+* L where
  toFun f := value p L f q
  map_one' := by simpa only [map_one] using value_C p L 1 q
  map_zero' := by simp [value]
  map_add' f g := by
    simp only [value,map_add,add_mul]
    exact ((norm_summable p L f hq).of_norm.tsum_add (norm_summable p L g hq).of_norm)
  map_mul' f g := by
    rw [value,value,value,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (norm_summable p L f hq) (norm_summable p L g hq)]
    apply tsum_congr
    intro n
    rw [coeff_mul,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    have eqn := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [← eqn,pow_add,map_mul]
    ring

theorem value_poly (P : Polynomial ℤ_[p]) (q : L) (hq : ‖q‖ < 1) :
    value p L (P : Weierstrass.Series p) q = (P.map (coeffMap p L)).eval q := by
  have e : (evalAt p L q hq).comp Polynomial.coeToPowerSeries.ringHom =
      Polynomial.eval₂RingHom (coeffMap p L) q := by
    apply Polynomial.ringHom_ext
    · intro c
      simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C] using! value_C p L c q
    · simpa only [RingHom.comp_apply,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,
        Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X] using! value_X p L q
  rw [Polynomial.eval_map]
  exact DFunLike.congr_fun e P

/-- Pointwise evaluation can have a kernel, but the germ of a nonzero series
is nonzero on a punctured neighbourhood of each disk point. -/
theorem eventually_value_ne_zero {f : Weierstrass.Series p} (hf : f ≠ 0) {β : L} (hβ : ‖β‖ < 1) :
    ∀ᶠ q in 𝓝[≠] β, value p L f q ≠ 0 := by
  let W := Weierstrass.prepare f hf
  have inj : Injective (coeffMap p L) := (algebraMap ℚ_[p] L).injective.comp Subtype.val_injective
  have Pnz := (Polynomial.map_ne_zero_iff inj).mpr W.distinguished.monic.ne_zero
  have nonroots : ∀ᶠ q in Filter.cofinite, (W.poly.map (coeffMap p L)).eval q ≠ 0 :=
    (Polynomial.finite_setOfPred_isRoot Pnz).compl_mem_cofinite
  filter_upwards [nonroots.filter_mono (nhdsNE_le_cofinite β),
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hβ)] with q hP hq
  change evalAt p L q hq f ≠ 0
  rw [W.equation,map_mul,map_mul]
  apply mul_ne_zero
  · change value p L (C _) q ≠ 0
    rw [value_C]
    exact (map_ne_zero_iff _ inj).mpr (pow_ne_zero _ (NeZero.ne _))
  · exact mul_ne_zero (by simpa [evalAt,value_poly p L _ q hq] using hP)
      (W.unit.isUnit.map (evalAt p L q hq)).ne_zero

/-- Evaluation of full series as actual meromorphic germs, with no choices of
local parameter, roots of polynomials, or leading coefficients. -/
def seriesGerm (β : L) (hβ : ‖β‖ < 1) : Weierstrass.Series p →+* DiscCenter.germs β where
  toFun f := DiscCenter.germOf β _ (value_analyticAt p L f hβ).meromorphicAt
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hβ)] with q hq
    exact map_one (evalAt p L q hq)
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun q ↦ by simp [value]
  map_add' f g := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hβ)] with q hq
    exact map_add (evalAt p L q hq) f g
  map_mul' f g := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hβ)] with q hq
    exact map_mul (evalAt p L q hq) f g

theorem seriesGerm_isUnit {β : L} (hβ : ‖β‖ < 1) {f : Weierstrass.Series p} (hf : f ≠ 0) :
    IsUnit (seriesGerm p L β hβ f) := by
  let V := value p L f
  let inv := DiscCenter.germOf β V⁻¹ (value_analyticAt p L f hβ).meromorphicAt.inv
  apply isUnit_iff_exists_inv.mpr
  refine ⟨inv, Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  filter_upwards [eventually_value_ne_zero p L hf hβ] with q hq
  exact mul_inv_cancel₀ hq

/-- The fraction field of all p-integral power series embeds into actual
meromorphic germs at every point of the open disk, including zero. -/
def fracGerm (β : L) (hβ : ‖β‖ < 1) : Weierstrass.Frac p →+* DiscCenter.germs β :=
  IsLocalization.lift (M := nonZeroDivisors (Weierstrass.Series p)) (S := Weierstrass.Frac p)
    (g := seriesGerm p L β hβ) (fun y ↦ seriesGerm_isUnit p L hβ (mem_nonZeroDivisors_iff_ne_zero.mp y.property))

@[simp] theorem fracGerm_series (β : L) (hβ : ‖β‖ < 1) (f : Weierstrass.Series p) :
    fracGerm p L β hβ (algebraMap _ _ f) = seriesGerm p L β hβ f := IsLocalization.lift_eq _ _

theorem fracGerm_injective (β : L) (hβ : ‖β‖ < 1) : Injective (fracGerm p L β hβ) :=
  (fracGerm p L β hβ).injective

/-- The original integral Fourier fraction field specializes canonically
to p-adic meromorphic germs, through the p-integral completion. -/
def integralGerm (β : L) (hβ : ‖β‖ < 1) : IntegralFourier.K →+* DiscCenter.germs β :=
  (fracGerm p L β hβ).comp (IntegralFourier.specialize ℤ_[p])

theorem integralGerm_series (β : L) (hβ : ‖β‖ < 1) (A : PowerSeries ℤ) :
    (integralGerm p L β hβ (algebraMap _ _ A)).val = (TateJ.value (K := L) A : Germ (𝓝[≠] β) L) := by
  rw [integralGerm,RingHom.comp_apply,IntegralFourier.specialize_series,fracGerm_series]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun q ↦ by simp [value,TateJ.value]

/-- Under the concrete fraction-field embedding, the integral Fourier
j-coordinate is the germ of the analytically evaluated Tate j-series. -/
theorem integralGerm_j (β : L) (hβ : ‖β‖ < 1) :
    (integralGerm p L β hβ IntegralFourier.j).val = (TateJ.j (K := L) : Germ (𝓝[≠] β) L) := by
  let _ : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hx : (algebraMap _ IntegralFourier.K (X : PowerSeries ℤ)) ≠ 0 :=
    (IsFractionRing.injective (PowerSeries ℤ) IntegralFourier.K).ne X_ne_zero |>.trans_eq (map_zero _)
  let J := DiscCenter.germOf β (TateJ.j : L → L)
    ((TateJ.analyticAt_value JFourier.unitSeries hβ).meromorphicAt.div analyticAt_id.meromorphicAt)
  change (integralGerm p L β hβ IntegralFourier.j).val = J.val
  apply congrArg Subtype.val
  rw [JFourier.integral_fraction,map_div₀,div_eq_iff ((integralGerm p L β hβ).injective.ne hx |>.trans_eq (map_zero _))]
  apply Subtype.ext
  rw [Subring.coe_mul, integralGerm_series, integralGerm_series]
  apply Germ.coe_eq.mpr
  have hq : ∀ᶠ q in 𝓝[≠] β, q ≠ 0 :=
    nhdsNE_le_cofinite β (Set.finite_singleton (0:L)).compl_mem_cofinite
  filter_upwards [hq] with q nz
  change TateJ.value JFourier.unitSeries q = TateJ.j q * TateJ.value X q
  have ex : TateJ.value (X : PowerSeries ℤ) q = q := by
    rw [TateJ.value,tsum_eq_single 1 (fun n h ↦ by simp [coeff_X,h])]
    simp
  rw [ex,TateJ.j,div_mul_cancel₀ _ nz]

omit [CompleteSpace L] [NormedAlgebra ℚ_[p] L] in
/-- The analytic order of a polynomial germ is its algebraic root multiplicity. -/
theorem polynomial_order (P : L[X]) (hP : P ≠ 0) (β : L) :
    meromorphicOrderAt (fun q ↦ P.eval q) β = (P.rootMultiplicity β : ℤ) := by
  obtain ⟨Q,eqn,not_dvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP β
  have hQ : Q.eval β ≠ 0 := fun h ↦ not_dvd (Polynomial.dvd_iff_isRoot.mpr h)
  apply (meromorphicOrderAt_eq_int_iff ((AnalyticOnNhd.eval_polynomial (𝕜 := L) P) β (Set.mem_univ _)).meromorphicAt).mpr
  refine ⟨fun q ↦ Q.eval q,(AnalyticOnNhd.eval_polynomial (𝕜 := L) Q) β (Set.mem_univ _),hQ,Eventually.of_forall (fun q ↦ ?_)⟩
  calc P.eval q = ((Polynomial.X - Polynomial.C β)^P.rootMultiplicity β * Q).eval q := congrArg (Polynomial.eval q) eqn
       _ = _ := by simp

/-- The order of each integral series is the root multiplicity of its actual
Weierstrass polynomial after extending coefficients to the given normed field. -/
theorem order_eq_rootMultiplicity {f : Weierstrass.Series p} (hf : f ≠ 0) {β : L} (hβ : ‖β‖ < 1) :
    meromorphicOrderAt (value p L f) β =
      (((Weierstrass.prepare f hf).poly.map (coeffMap p L)).rootMultiplicity β : ℤ) := by
  let W := Weierstrass.prepare f hf
  let c := coeffMap p L ((p:ℤ_[p])^W.content)
  let P := W.poly.map (coeffMap p L)
  let U := fun q : L ↦ c * value p L W.unit.val q
  have inj : Injective (coeffMap p L) := (algebraMap ℚ_[p] L).injective.comp Subtype.val_injective
  have cn : c ≠ 0 := (map_ne_zero_iff _ inj).mpr (pow_ne_zero _ (NeZero.ne _))
  have pn : P ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr W.distinguished.monic.ne_zero
  have un : U β ≠ 0 := mul_ne_zero cn (W.unit.isUnit.map (evalAt p L β hβ)).ne_zero
  have hu : AnalyticAt L U β := analyticAt_const.mul (value_analyticAt p L _ hβ)
  have fact : value p L f =ᶠ[𝓝[≠] β] (fun q ↦ P.eval q) * U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds hβ)] with q hq
    change evalAt p L q hq f = P.eval q * (c * value p L W.unit.val q)
    calc (evalAt p L q hq) f = _ := congrArg (evalAt p L q hq) W.equation
         _ = _ := ?_
    rw [map_mul,map_mul]
    change value p L (C _) q * (value p L (W.poly : Weierstrass.Series p) q * _) = _
    rw [value_C,value_poly p L _ q hq]
    change c*(P.eval q*value p L W.unit.val q) = _
    ring
  rw [meromorphicOrderAt_congr fact,meromorphicOrderAt_mul ((AnalyticOnNhd.eval_polynomial (𝕜 := L) P) β (Set.mem_univ _)).meromorphicAt hu.meromorphicAt,
    polynomial_order L P pn β,hu.meromorphicOrderAt_eq,hu.analyticOrderAt_eq_zero.mpr un]
  simp [P,W]

end OggCES.J0.PadicDisc
