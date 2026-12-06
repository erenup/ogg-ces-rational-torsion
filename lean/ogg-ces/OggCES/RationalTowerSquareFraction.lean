import OggCES.RationalTowerIntegralFraction
import OggCES.RationalTowerSquareNormalization
import OggCES.TowerMultiplyCoordinate
import OggCES.AllLevelEtaTwist

/-! # A tower square with rational Fourier fraction at a prescribed width -/

noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier IntegralFourier PowerSeries

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

theorem integerFractionAt_substitute {w r W : ℕ} (hw : 0 < w) (hr : 0 < r) (hW : 0 < W)
    (same : W = w*r) (a : K) :
    integerFractionAt hW (substitute r hr.ne' a) = integerFractionAt hw a := by
  subst W
  change embedAt hW (specialize ℂ (substitute r hr.ne' a)) = _
  rw [specialize_substitute_complex hr]
  exact embed_change hw hr _

theorem integerFractionAt_fixed {w : ℕ} (hw : 0 < w) (a : K) (σ : ℂ ≃+* ℂ) :
    coefficientEquiv σ (integerFractionAt hw a) = integerFractionAt hw a := by
  have emb : integerFractionAt hw a = laurentAt hw (JFourier.asLaurent ℂ a) :=
    (laurentAt_classical hw (specialize ℂ a)).symm
  rw [emb, laurentAt_galois, ← FourierBaseChange.coefficients_asLaurent ℂ, FourierGalois.act_rational]

/-- A constant represented by a fraction of two integral power series is rational.
A single nonzero coefficient of the denominator suffices. -/
theorem integerFractionAt_constant {w : ℕ} (hw : 0 < w) {a : K} {c : ℂ}
    (eqn : integerFractionAt hw a = HahnSeries.C c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨A, B, hB, rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) a
  have bn : B ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB
  have nb : integerFractionAt hw (algebraMap (PowerSeries ℤ) K B) ≠ 0 :=
    (map_ne_zero _).2 (by simpa only [map_zero] using (IsFractionRing.injective (PowerSeries ℤ) K).ne bn)
  rw [map_div₀] at eqn
  have mul := (div_eq_iff nb).mp eqn
  rw [integerFractionAt_series, integerFractionAt_series] at mul
  obtain ⟨i, hi⟩ : ∃ i : ℕ, B.coeff i ≠ 0 := by
    by_contra! zero
    exact bn (PowerSeries.ext fun j ↦ by simp [zero j])
  have coeff := congrArg (fun z : PuiseuxAmbient ↦ z.coeff ((i:ℚ)/w)) mul
  change (seriesAt hw (A.map (Int.castRingHom ℂ))).coeff ((i:ℚ)/w) =
    (HahnSeries.single 0 c * seriesAt hw (B.map (Int.castRingHom ℂ))).coeff ((i:ℚ)/w) at coeff
  rw [HahnSeries.coeff_single_zero_mul, series_coeff, series_coeff, coeff_map, coeff_map] at coeff
  refine ⟨(A.coeff i : ℚ)/(B.coeff i : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff (Int.cast_ne_zero.mpr hi)).mpr coeff

/-- After a common enlargement of the width, a nonzero rational Fourier fraction
which is a square in the congruence tower is a rational scalar times a square
of another integral Fourier fraction. -/
theorem rational_fraction_of_tower_square {w : ℕ} (hw : 0 < w) (f : Kˣ) (x : tower)
    (power : x.val^2 = integerFractionAt hw f.val) :
    ∃ r : ℕ+, ∃ q : ℚˣ, ∃ b : Kˣ, Units.map (substitute r r.property.ne').toMonoidHom f =
      Units.map (algebraMap ℚ K).toMonoidHom q * b^2 := by
  have nf : integerFractionAt hw f.val ≠ 0 := (map_ne_zero _).2 f.ne_zero
  have nxv : x.val ≠ 0 := fun h ↦ nf (by rw [← power, h]; norm_num)
  have nx : x ≠ 0 := fun h ↦ nxv (congrArg Subtype.val h)
  obtain ⟨c, nc, rat⟩ := normalize_rational_square x nx (fun σ ↦ by rw [power]; exact integerFractionAt_fixed hw f.val σ)
  let y := x/(constantGenerator c).value
  obtain ⟨r, a, ev⟩ := rational_tower_integral_fraction y rat
  let E := integerFractionAt (Nat.mul_pos hw r.property)
  let b := substitute w hw.ne' a
  let u := substitute r r.property.ne' f.val
  have evalB : E b = y.val := (integerFractionAt_substitute r.property hw _ (Nat.mul_comm w r.val) a).trans ev
  have evalU : E u = x.val^2 := (integerFractionAt_substitute hw r.property _ rfl f.val).trans power.symm
  have cc : HahnSeries.C (Γ := ℚ) (c:ℂ) ≠ 0 := (map_ne_zero _).2 nc
  have yv : y.val = x.val / HahnSeries.C (c:ℂ) := by
    change x.val / (constantGenerator c).value.val = _
    rw [constantGenerator_val]
  have nb : b ≠ 0 := fun h ↦ (div_ne_zero nxv cc) (by rw [← yv, ← evalB, h, map_zero])
  have scalar : E (u/b^2) = HahnSeries.C ((c:ℂ)^2) := by
    rw [map_div₀, map_pow, evalU, evalB, yv, map_pow, ← div_pow]
    congr 1
    field_simp
  obtain ⟨q, hq⟩ := integerFractionAt_constant _ scalar
  have nq : q ≠ 0 := fun h ↦ pow_ne_zero 2 nc (hq.symm.trans (by simp [h]))
  have kr : u/b^2 = (q:K) := E.injective (by
    rw [scalar, ← hq, map_ratCast, map_ratCast])
  exact ⟨r, Units.mk0 q nq, Units.mk0 b nb, Units.ext ((div_eq_iff (pow_ne_zero 2 nb)).mp kr)⟩

end OggCES.CDT.WeakFields

