import OggCES.HeckeDivisors
import OggCES.FourierCorrespondences
import OggCES.RationalDivisors
import OggCES.ReductionKernel
import OggCES.FrobeniusPoints

/-! Good-reduction data for a single rational divisor presentation at a fixed level. -/

section
noncomputable section

universe uSpecial

namespace OggCES.J0.LargePrime

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]
variable {ℓ N : ℕ} [Fact ℓ.Prime] [NeZero N]
variable {v : F →+ Y} {fourier : F →+ Additive (Weierstrass.Frac ℓ)ˣ}

/-- The global correspondence on the fixed curve and the comparison with its
special fiber. Both its boundary multiplicities and its Fourier transformation
are specified before passing to patterns or rational cuspidal classes. -/
structure GoodPrimeGeometry (C : RationalDivisors.CurvePresentation ℓ N v fourier)
    (r : ℕ) (hr : r.Prime) (good : ¬r ∣ N) where
  Special : Type uSpecial
  [specialGroup : AddCommGroup Special]
  onFunctions : F →+ F
  onDivisors : C.Div →+ C.Div
  principal_hecke : ∀ f, C.principal (onFunctions f) = onDivisors (C.principal f)
  support : ∀ d, C.restrict d = 0 → C.restrict (onDivisors d) = 0
  boundary : ∀ d, C.restrict d = 0 → ∀ s b,
    C.cusps.orders (onDivisors d) (cuspOfLabel ⟨s,b⟩) =
      ∑ a, CuspDivisorComparison.goodHeckeMultiplicity r (ZMod.unitOfCoprime r (hr.coprime_iff_not_dvd.mpr good)) s a b *
        C.cusps.orders d (cuspOfLabel ⟨s,a⟩)
  fourier_hecke : ∀ f, (fourier (onFunctions f)).toMul =
    Weierstrass.heckeFrac r hr (fourier f).toMul (fourier f).toMul
  reduction : (C.Div ⧸ C.principal.range) →+ Special
  frobenius : Special →+ Special
  verschiebung : Special →+ Special
  specialFiber : letI : Fact r.Prime := ⟨hr⟩
    SpecialFiberPoints r reduction frobenius
  graphs : letI : Fact r.Prime := ⟨hr⟩
    FrobeniusDivisorGraphs r frobenius verschiebung
  specialize : letI : Fact r.Prime := ⟨hr⟩
    C.Div →+ graphs.DivZero
  specialize_class : letI : Fact r.Prime := ⟨hr⟩
    ∀ d, graphs.classMap (specialize d) = reduction (QuotientAddGroup.mk' C.principal.range d)
  specialize_hecke : letI : Fact r.Prime := ⟨hr⟩
    ∀ d, (specialize (onDivisors d)).val = graphs.graphSum (specialize d).val
  reductionChart : letI : Fact r.Prime := ⟨hr⟩
    ReductionChart r reduction

attribute [instance] GoodPrimeGeometry.specialGroup

/-- The correspondence equality on divisor representatives specializes to
the Eichler–Shimura relation on the reduction of rational classes. -/
theorem GoodPrimeGeometry.eichlerShimura {C : RationalDivisors.CurvePresentation ℓ N v fourier}
    {r : ℕ} {hr : r.Prime} {good : ¬ r ∣ N} (H : GoodPrimeGeometry C r hr good) (d : C.Div) :
    H.reduction (QuotientAddGroup.mk' C.principal.range (H.onDivisors d)) =
      H.frobenius (H.reduction (QuotientAddGroup.mk' C.principal.range d)) +
      H.verschiebung (H.reduction (QuotientAddGroup.mk' C.principal.range d)) := by
  let _ : Fact r.Prime := ⟨hr⟩
  rw [← H.specialize_class, ← H.specialize_class]
  exact H.graphs.class_of_graphSum _ _ (H.specialize_hecke d)

def GoodPrimeGeometry.toHeckeAtPrime {C : RationalDivisors.CurvePresentation ℓ N v fourier}
    {r : ℕ} {hr : r.Prime} {good : ¬ r ∣ N} (H : GoodPrimeGeometry C r hr good) :
    HeckeAtPrime ℓ r N v ((Weierstrass.pattern ℓ).comp fourier) where
  Div := C.Div
  Special := H.Special
  principal := C.principal
  restrict := C.restrict
  restrict_surjective := C.restrict_surjective
  open_principal := C.open_principal
  constant_pattern := C.constant_pattern
  cusps := C.cusps
  onFunctions := H.onFunctions
  onDivisors := H.onDivisors
  principal_hecke := H.principal_hecke
  cuspCorrespondence := CuspDivisorComparison.HeckeCorrespondence.ofGoodPrime C.cusps hr good H.onDivisors H.support H.boundary
  reduction := H.reduction
  frobenius := H.frobenius
  verschiebung := H.verschiebung
  frobenius_rational := by
    let _ : Fact r.Prime := ⟨hr⟩
    exact H.specialFiber.frobenius_rational
  verschiebung_frobenius := by
    let _ : Fact r.Prime := ⟨hr⟩
    exact H.graphs.verschiebung_frobenius
  eichlerShimura := H.eichlerShimura
  reduction_injective := by
    let _ : Fact r.Prime := ⟨hr⟩
    exact H.reductionChart.reduction_injective
  pattern_hecke f _ n _ := congrFun (goodPrimePattern fourier H.onFunctions hr H.fourier_hecke f) n

end OggCES.J0.LargePrime
