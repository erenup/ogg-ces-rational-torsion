import OggCES.UpstreamFiniteHecke
import OggCES.UpstreamGeometricNorm
import OggCES.UpstreamGeometricLegs
import OggCES.UpstreamHeckeClasses
import OggCES.UpstreamHeckeComparison

/-!
# Hecke correspondences on geometric and rational divisors

Restriction of places gives the pullback multiplicities. The proper norm on the other
leg counts each rational residue degree by the points of its geometric fiber.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactChart CompactWeil FourierGalois GlobalTate
  ModularCurve NormalizedCharts

variable (N r : ℕ) [NeZero N] [NeZero r]
local notation "hn" => NeZero.ne N
local notation "hr" => NeZero.ne r
local notation "hb" => Nat.mul_ne_zero hr hn

set_option backward.isDefEq.respectTransparency false
local instance (priority := 999999) cycleConstants (k : Type) [Field k] [CharZero k]
    (n : ℕ) (h : n ≠ 0) : Algebra k (field k n h) := (field k n h).toSubalgebra.algebra

/-- The two geometric legs of the correspondence act on rational cycles by the compact
Hecke correspondence at all places, including those at infinity. -/
theorem geometric_correspondence_on_cycles (D : Weil (model ℚ N hn)) :
    letI := hasPrincipalDivisors Constants hb
    divisorEquiv hn (Divisor.correspondence (geometricBeta Constants N r)
      (geometricAlpha Constants N r) (geometricBeta_finite Constants N r).to_isIntegral
      (geometricAlpha_finite Constants N r).to_isIntegral
      ((divisorEquiv hn).symm (pullback Constants N hn D))) =
        pullback Constants N hn (CompactHecke.onDivisors hn hr D) := by
  let := hasPrincipalDivisors Constants hb
  let fi : (actualAlpha (N := N) (r := r)).toRingHom.Finite :=
    (Forgetful.finite_separable hn hb (dvd_mul_left N r)).1
  have beta := geometric_pullback_eq hn hb (Degeneracy.inclusion hn hb hr (dvd_refl _))
    (Degeneracy.finite_separable hn hb hr (dvd_refl _)).1 (geometricBeta Constants N r)
    (geometricBeta_finite Constants N r).to_isIntegral (geometricBeta_rational Constants N r) D
  have left := (divisorEquiv (k := Constants) hb).injective
    (beta.trans ((divisorEquiv (k := Constants) hb).apply_symm_apply _).symm)
  have alpha := norm_constant_extension (M := N) (N := r * N) (actualAlpha (N := N) (r := r)) fi
    (geometricAlpha Constants N r) (geometricAlpha_finite Constants N r).to_isIntegral
    (geometricAlpha_rational Constants N r) (geometricAlpha_lift N r)
    (fun v ↦ (restrict_place hn hb _ fi _ fi.to_isIntegral (fun _ ↦ rfl) v).1)
    (CompactHecke.dilatePull hn hr D)
  rw [Divisor.correspondence, AddMonoidHom.comp_apply, left]
  exact alpha.trans (congrArg (pullback Constants N hn)
    (norm_comparison hn hb (dvd_mul_left N r) (CompactHecke.dilatePull hn hr D)))


private theorem conjugate_cycle {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : A ≃+ B) (f : B ≃+ C) (T : A → A) (S : B → B)
    (commutes : ∀ x, e (T x) = S (e x)) (a b : C) (image : f (S (f.symm a)) = b) :
    (e.trans f) (T ((e.trans f).symm a)) = b := by
  change f (e (T (e.symm (f.symm a)))) = b
  rw [commutes, e.apply_symm_apply]
  exact image

private theorem field_hecke_cycles (k : Type) [Field k] [CharZero k] :
    letI := fullPrincipal k (N*r)
    letI := hasPrincipalDivisors k hb
    ∀ d, changeDivisors (geometric_field k N)
      (heckeDivBar (heckeAlphaBar_finite k N r).to_isIntegral (heckeBetaBar_finite k N r).to_isIntegral d) =
      Divisor.correspondence (geometricBeta k N r) (geometricAlpha k N r)
        (geometricBeta_finite k N r).to_isIntegral (geometricAlpha_finite k N r).to_isIntegral
        (changeDivisors (geometric_field k N) d) := by
  let := fullPrincipal k (N*r)
  let := hasPrincipalDivisors k hb
  exact change_correspondence (geometric_field k N) (geometric_level k N r)
    (heckeBetaBar k N r) (heckeAlphaBar k N r) (geometricBeta k N r) (geometricAlpha k N r)
    (heckeBetaBar_finite k N r).to_isIntegral (heckeAlphaBar_finite k N r).to_isIntegral
    (geometricBeta_finite k N r).to_isIntegral (geometricAlpha_finite k N r).to_isIntegral
    (compare_geometricBeta (N := N) (r := r) k) (compare_geometricAlpha k N r)

/-- Base change intertwines the full Laurent-field Hecke correspondence and the
rational compact correspondence on actual cycles. -/
theorem heckeDivBar_baseChange (D : Weil (model ℚ N hn)) :
    letI := fullPrincipal Constants (N*r)
    geometricWeil N (heckeDivBar
      (heckeAlphaBar_finite Constants N r).to_isIntegral
      (heckeBetaBar_finite Constants N r).to_isIntegral (baseChangedCycle N D)) =
        pullback Constants N hn (CompactHecke.onDivisors hn hr D) := by
  let := fullPrincipal Constants (N*r)
  let := hasPrincipalDivisors Constants hb
  exact conjugate_cycle (changeDivisors (geometric_field Constants N)) (divisorEquiv hn)
    (heckeDivBar (heckeAlphaBar_finite Constants N r).to_isIntegral (heckeBetaBar_finite Constants N r).to_isIntegral)
    (Divisor.correspondence (geometricBeta Constants N r) (geometricAlpha Constants N r)
      (geometricBeta_finite Constants N r).to_isIntegral (geometricAlpha_finite Constants N r).to_isIntegral)
    (field_hecke_cycles N r Constants) (pullback Constants N hn D) _ (geometric_correspondence_on_cycles N r D)

end OggCES.J0.UpstreamModular
