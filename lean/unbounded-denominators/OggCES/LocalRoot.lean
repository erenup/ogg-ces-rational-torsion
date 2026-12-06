module

public import OggCES.EulerRoot
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Expand

/-! Local integral roots in the proof of the congruence-root lemma. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.LocalRoot

open PowerSeries

/-- A unit exponent admits a normalized integral root in the X-adic topology. -/
theorem exists_root_of_isUnit {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (hn : 0 < n)
    (hu : IsUnit (n : R)) (f : PowerSeries R) (hf : constantCoeff f = 1) :
    ∃ g : (PowerSeries R)ˣ, constantCoeff g.val = 1 ∧ g.val^n = f := by
  let I : Ideal (PowerSeries R) := Ideal.span {X}
  let P : Polynomial (PowerSeries R) := Polynomial.X^n - Polynomial.C f
  have monic : P.Monic := Polynomial.monic_X_pow_sub_C f hn.ne'
  have memI (g : PowerSeries R) : g ∈ I ↔ constantCoeff g = 0 :=
    Ideal.mem_span_singleton.trans X_dvd_iff
  have root : P.eval 1 ∈ I := (memI _).2 (by simp [P, hf])
  have deriv : P.derivative.eval 1 = (n : PowerSeries R) := by simp [P, Polynomial.derivative_X_pow]
  have unit : IsUnit (P.derivative.eval 1) := deriv ▸ (by simpa using hu.map (C (R := R)))
  obtain ⟨g, hg, hclose⟩ := HenselianRing.is_henselian P monic 1 root (unit.map (Ideal.Quotient.mk I))
  have h1 : constantCoeff g = 1 := by simpa [sub_eq_zero] using (memI _).1 hclose
  have gu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (h1 ▸ isUnit_one)
  exact ⟨gu.unit, by simpa using h1, by simpa [P, Polynomial.IsRoot, sub_eq_zero] using hg⟩

/-- Translation by a root of unity fixes every series in Xʳ. -/
theorem rescale_expand {R : Type*} [CommRing R] (r : ℕ) (hr : r ≠ 0)
    (ζ : R) (hζ : ζ^r = 1) (v : PowerSeries R) :
    rescale ζ (expand r hr v) = expand r hr v := by
  ext i
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_mul, hζ, one_pow, one_mul]
  · rw [mul_zero]

/-- At the prime dividing the exponent, the translated quotient of the
unit part has an integral normalized root after adjoining the translating root of unity. -/
theorem translated_ratio_root {A R : Type*} [CommRing A] [CommRing R] (ι : A →+* R)
    (r n : ℕ) (hr : r ≠ 0) (ζ : R) (hζ : ζ^r = 1) (w v h : PowerSeries A)
    (hh : constantCoeff h = 1) (hw : w = expand r hr v * h^n) :
    ∃ g : (PowerSeries R)ˣ, constantCoeff g.val = 1 ∧
      rescale ζ (map ι w) = map ι w * g.val^n := by
  let H := map ι h
  have h1 : constantCoeff H = 1 := by
    change ι (constantCoeff h) = _
    rw [hh, map_one]
  let u : (PowerSeries R)ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (h1 ▸ isUnit_one)).unit
  have eu : u.val = H := IsUnit.unit_spec _
  let t := Units.map (rescale ζ).toMonoidHom u / u
  have et : (t : PowerSeries R) * H = rescale ζ H := by
    have eqn : t * u = Units.map (rescale ζ).toMonoidHom u := div_mul_cancel _ _
    simpa [eu] using congrArg Units.val eqn
  have hconst : constantCoeff (rescale ζ H) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, h1]
  refine ⟨t, ?_, ?_⟩
  · simpa [h1, hconst] using congrArg constantCoeff et
  · rw [hw, map_mul, map_pow, map_mul, map_pow, PowerSeries.map_expand, rescale_expand r hr ζ hζ]
    change _ * (rescale ζ H)^n = _ * H^n * t.val^n
    rw [← et, mul_pow]
    ring

end OggCES.J0.LocalRoot
