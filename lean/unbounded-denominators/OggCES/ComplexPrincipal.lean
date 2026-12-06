module

public import OggCES.RationalDivisors
public import OggCES.MeromorphicRootGluing

/-! The orders pulled back to ℍ determine both analytic Kummer roots. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.LargePrime

open Filter
open scoped Topology

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]
variable {p N : ℕ} [Fact p.Prime] [NeZero N]
  {v : F →+ Y} {fourier : F →+ Additive (Weierstrass.Frac p)ˣ}

/-- Complex realization of a rational function and restriction of its open divisor
to a local order on the upper half-plane, including ramification multiplicity. -/
structure ComplexPrincipal (C : RationalDivisors.CurvePresentation p N v fourier) where
  value : F → ℂ → ℂ
  represents : ∀ f, C.represents f (fun z : UpperHalfPlane ↦ value f z)
  meromorphic : ∀ f, MeromorphicOn (value f) {z | 0 < z.im}
  valuation : UpperHalfPlane → Y →+ ℤ
  order : ∀ f (z : UpperHalfPlane), meromorphicOrderAt (value f) (z : ℂ) = (valuation z (v f) : ℤ)

def AnalyticRoot (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ R : ℂ → ℂ, MeromorphicNFOn R {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → R^n =ᶠ[𝓝[≠] z] f

def quotientOfTranslate (r : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun z ↦ f (z + ((r : ℂ)⁻¹))) / f

namespace ComplexPrincipal

variable {C : RationalDivisors.CurvePresentation p N v fourier} (A : ComplexPrincipal C)

theorem root_of_divisor (f : F) (hf : Allowed v p f) : AnalyticRoot p (A.value f) := by
  obtain ⟨d,hd⟩ := hf
  refine exists_meromorphic_root_upperHalfPlane (A.meromorphic f) ?_ (Fact.out : p.Prime).pos ?_
  · intro z hz
    rw [A.order f ⟨z,hz⟩]
    exact WithTop.coe_ne_top
  · intro z hz
    rw [A.order f ⟨z,hz⟩, WithTop.untop₀_coe, hd, map_nsmul]
    exact ⟨A.valuation ⟨z,hz⟩ d, by simp⟩

theorem translated_root (r : ℕ) (f : F) (hf : Allowed v p f) :
    AnalyticRoot p (quotientOfTranslate r (A.value f)) := by
  let t := (r : ℂ)⁻¹
  have ti : t.im = 0 := by simp [t,Complex.inv_im]
  have pos (z : ℂ) (hz : 0 < z.im) : 0 < (z+t).im := by simpa [Complex.add_im,ti] using hz
  have mer (z : ℂ) (hz : 0 < z.im) : MeromorphicAt (fun w ↦ A.value f (w+t)) z :=
    (A.meromorphic f (z+t) (pos z hz)).comp_analyticAt (g := fun w : ℂ ↦ w+t) (analyticAt_id.add analyticAt_const)
  have ord (z : ℂ) (hz : 0 < z.im) : meromorphicOrderAt (quotientOfTranslate r (A.value f)) z =
      ((A.valuation ⟨z+t,pos z hz⟩ (v f) - A.valuation ⟨z,hz⟩ (v f) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((fun w ↦ A.value f (w+t)) / A.value f) z = _
    rw [meromorphicOrderAt_div (mer z hz) (A.meromorphic f z hz),
      meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
      A.order f ⟨z+t,pos z hz⟩, A.order f ⟨z,hz⟩]
    norm_cast
  refine exists_meromorphic_root_upperHalfPlane (f := quotientOfTranslate r (A.value f))
    (fun z hz ↦ (mer z hz).div (A.meromorphic f z hz)) ?_ (Fact.out : p.Prime).pos ?_
  · intro z hz
    rw [ord z hz]
    exact WithTop.coe_ne_top
  · obtain ⟨d,hd⟩ := hf
    intro z hz
    rw [ord z hz, WithTop.untop₀_coe, hd, map_nsmul, map_nsmul]
    exact ⟨A.valuation ⟨z+t,pos z hz⟩ d - A.valuation ⟨z,hz⟩ d, by simp [mul_sub]⟩

end ComplexPrincipal
end OggCES.J0.LargePrime
