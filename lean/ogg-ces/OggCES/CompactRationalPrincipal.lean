import OggCES.CompactChartScalar

/-! Descent of geometric principal divisors to rational functions on the
proper normalized Fourier curve. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry NormalizedCharts GlobalTate FourierGalois CompactWeil IsDedekindDomain
variable (N : ℕ) (hn : N ≠ 0)
instance constantsIntegral : Algebra.IsIntegral ℚ Constants :=
  ⟨fun x ↦ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral⟩

local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "C" => model ℚ N hn
local notation "Y" => model Constants N hn
local notation "i" => rationalInclusion Constants N hn
local instance : Algebra K E := (rationalInclusion Constants N hn).toAlgebra

/-- Coefficient description of extension of Weil divisors to algebraically
closed constants. The two affine normalizations are unramified at every
closed point, so all multiplicities are one. -/
def Extends (d : Weil C) (D : Weil Y) : Prop :=
  ∀ (s : Bool) (v : HeightOneSpectrum (ring s ℚ N hn)) (w : HeightOneSpectrum (ring s Constants N hn)),
    w.asIdeal.LiesOver v.asIdeal → D (point s Constants N hn w) = d (point s ℚ N hn v)

theorem extends_principal (f : Kˣ) :
    Extends N hn (fourierPrincipal ℚ N hn (Additive.ofMul f))
      (fourierPrincipal Constants N hn (Additive.ofMul (Units.map (i).toMonoidHom f))) := by
  intro s v w hw
  rw [principal_order,principal_order]
  exact congrArg (fun t ↦ -WithZero.log t) (valuation_base s Constants N hn v w hw f.val)

/-- The coefficients of the pullback determine the rational divisor. -/
theorem base_unique {d e : Weil C} {D : Weil Y} (hd : Extends N hn d D)
    (he : Extends N hn e D) : d = e := by
  ext x
  obtain ⟨s,v,rfl⟩ := cover ℚ N hn x
  obtain ⟨w,hw⟩ := exists_above s Constants N hn v
  exact (hd s v w hw).symm.trans (he s v w hw)

/-- A rational divisor whose geometric pullback is principal is principal
in the rational Fourier field, with matching normalized generator. -/
theorem rational_generator {d : Weil C} (f : Eˣ) (h : Extends N hn d (fourierPrincipal Constants N hn (Additive.ofMul f))) :
    ∃ g : Kˣ, fourierPrincipal ℚ N hn (Additive.ofMul g) = d ∧
      OggCES.KummerGalois.expansionLC (InfinitySection.embedding Constants N hn) (Units.map (i).toMonoidHom g) = 1 := by
  have invariant (σ : Gal(E/K)) : fourierPrincipal Constants N hn (Additive.ofMul (Units.map σ.toMonoidHom f)) =
      fourierPrincipal Constants N hn (Additive.ofMul f) := by
    ext x
    obtain ⟨s,w,rfl⟩ := cover Constants N hn x
    rw [principal_order,principal_order]
    apply conjugate_order s N hn σ w f d
    intro v z hz
    exact (principal_order s Constants N hn f z).symm.trans (h s v z hz)
  obtain ⟨g,hg,hLC⟩ := normalized_rational_generator N hn f invariant
  refine ⟨g,base_unique N hn ?_ h,hLC⟩
  exact hg ▸ extends_principal N hn g

end OggCES.J0.CompactChart
