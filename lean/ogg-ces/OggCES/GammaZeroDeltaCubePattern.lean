import OggCES.GammaZeroDeltaCuspDivisors
import OggCES.GammaZeroCubicGeometricDescent

/-! # The ternary pattern of every discriminant ratio on X₀(N) -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular IntegralFourier PowerSeries

variable (N : ℕ) [NeZero N]
local notation "F₀" => modularFunctionFieldFull N
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N

private def deltaSource (d : N.divisors) : F₀ˣ := by
  let : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'⟩
  let h : modularUnitSeries d.val ∈ F₀ := full_degeneracy_le (divisorDvd N d)
    (modularFunctionField_le_full _ (modularUnitSeries_mem_modularFunctionField_all _))
  exact Units.mk0 (⟨modularUnitSeries d.val, h⟩ : F₀)
    (fun eqn => modularUnitSeries_ne_zero d.val (congrArg Subtype.val eqn))

/-- The rational Fourier unit associated to the actual ratio Δ(z)/Δ(dz). -/
def deltaFourier (d : N.divisors) : (jField N)ˣ :=
  Units.map (RationalFourier.fieldEquiv N).symm.toMonoidHom (deltaSource N d)

private def formalDelta : K := algebraMap (PowerSeries ℤ) K (X * dedekindEtaUnit)

private theorem laurent_delta : RationalFourier.laurent formalDelta = deltaSeries := by
  change RationalFourier.laurent (algebraMap (PowerSeries ℤ) K (X * dedekindEtaUnit)) = _
  rw [RationalFourier.laurent_series, map_mul, PowerSeries.map_X, map_mul, HahnSeries.ofPowerSeries_X]
  rfl

private theorem parameter_pattern (x : Kˣ) (hx : x.val = algebraMap (PowerSeries ℤ) K X) :
    Weierstrass.pattern 3 (padic 3 (Additive.ofMul x)) = 0 := by
  have same : (padic 3 (Additive.ofMul x)).toMul = Weierstrass.parameter 3 := by
    apply Units.ext
    change specialize ℤ_[3] x.val = algebraMap (Weierstrass.Series 3) _ X
    rw [hx, specialize_series, PowerSeries.map_X]
  change EulerRoot.pattern 3 (Weierstrass.unitPart (padic 3 (Additive.ofMul x)).toMul).val = 0
  rw [same, Weierstrass.unitPart_parameter]
  exact (EulerRoot.padic_root_iff_pattern_zero 3 1 (by simp)).mp ⟨1, by simp⟩

/-- The normalized ternary Fourier pattern of Δ(z)/Δ(dz) vanishes for every
positive level and every divisor, whether or not the ratio is a cube at that level. -/
theorem deltaFourier_pattern (d : N.divisors) :
    RationalFourier.fourierPattern 3 N (Additive.ofMul (deltaFourier N d)) = 0 := by
  let : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'⟩
  let i := algebraMap (PowerSeries ℤ) K
  have inj : Function.Injective i := IsFractionRing.injective _ _
  let q := Units.mk0 (i X) ((map_ne_zero_iff i inj).mpr PowerSeries.X_ne_zero)
  have neEta : etaProd ≠ 0 := fun e => one_ne_zero (constantCoeff_etaProd.symm.trans (e ▸ map_zero _))
  let a := Units.mk0 (i etaProd) ((map_ne_zero_iff i inj).mpr neEta)
  let S := substitute d.val (NeZero.ne d.val)
  let b := Units.map S.toMonoidHom a
  let F := deltaFourier N d
  have value : F.val.val = formalDelta / S formalDelta := by
    apply RationalFourier.laurent.injective
    have h : (RationalFourier.fieldEquiv N) F.val = (deltaSource N d).val :=
      (RationalFourier.fieldEquiv N).apply_symm_apply _
    change ((RationalFourier.fieldEquiv N F.val : F₀) : LaurentSeries ℚ) = _
    rw [h, map_div₀, show S formalDelta = substitute d.val (NeZero.ne d.val) formalDelta from rfl,
      RationalFourier.laurent_substitute, laurent_delta]
    rfl
  have factor : formalDelta = q.val * a.val^24 := by
    change i (X * etaProd^24) = i X * (i etaProd)^24
    rw [map_mul, map_pow]
  have subq : S q.val = q.val^d.val := by
    change substitute d.val (NeZero.ne d.val) (i X) = (i X)^d.val
    rw [substitute_series, PowerSeries.expand_X, map_pow]
  have raw : fourier N (Additive.ofMul F) =
      (Additive.ofMul q + (24 : ℕ) • Additive.ofMul a) -
      (d.val • Additive.ofMul q + (24 : ℕ) • Additive.ofMul b) := by
    apply Additive.toMul.injective
    apply Units.ext
    simp only [toMul_sub, toMul_add, toMul_nsmul, toMul_ofMul, Units.val_div_eq_div_val,
      Units.val_mul, Units.val_pow_eq_pow_val]
    change F.val.val = (q.val*a.val^24)/(q.val^d.val*b.val^24)
    rw [value, factor, map_mul, map_pow, subq]
    rfl
  let P := (Weierstrass.pattern 3).comp (padic 3)
  have qp : P (Additive.ofMul q) = 0 := parameter_pattern q rfl
  have kill (g : Additive Kˣ) : (24 : ℕ) • P g = 0 := by
    funext n
    change (24 : ℕ) • (P g n) = 0
    rw [nsmul_eq_mul, Nat.cast_ofNat, show (24 : ZMod 3) = 0 by decide, zero_mul]
  change P (fourier N (Additive.ofMul F)) = 0
  rw [raw, map_sub, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, qp, kill, kill,
    nsmul_zero, zero_add, zero_sub, neg_zero]

/-- The same Fourier unit gives the principal divisor and its geometric orders
in the signed discriminant construction. -/
theorem delta_divisor_fourier_orders (d : N.divisors) :
    ∃ D : Cuspidal.rationalDivisors N, rationalDivisorClass N D = 0 ∧
      (∀ v : Place C E, v.ord (CharPModel.jBar N) < 0 →
        D.val.val v = v.ord (geometricCoordinate N (divisorDvd N d)) - v.ord (CharPModel.jBar N)) ∧
      ∀ v : Place C E, D.val.val v = v.ord (RationalFourier.geometric N (deltaFourier N d).val) := by
  let : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'⟩
  obtain ⟨D, hz, ord⟩ := exists_delta_divisor N d
  have mem : modularUnitSeries d.val ∈ F₀ := (deltaSource N d).val.property
  have hu : RationalFourier.geometric N (deltaFourier N d).val = rationalFunctionHom F₀ (deltaSource N d).val :=
    congrArg (rationalFunctionHom F₀) ((RationalFourier.fieldEquiv N).apply_symm_apply _)
  refine ⟨D, hz, ord, fun v => ?_⟩
  rw [hu]
  by_cases pole : v.ord (CharPModel.jBar N) < 0
  · exact (ord v pole).trans (ord_coeffEmb_modularUnitSeries_eq_sub_of_ord_jqModC_neg N v pole d (divisorDvd N d) mem).symm
  · exact (D.property.1 v (le_of_not_gt pole)).trans
      (ord_coeffEmb_modularUnitSeries_eq_zero_of_not_isCusp N d (divisorDvd N d) mem v
        (fun h => pole ((isCusp_iff_ord_neg _ v).mp h))).symm

end OggCES.J0.AtkinLehnerSigns

