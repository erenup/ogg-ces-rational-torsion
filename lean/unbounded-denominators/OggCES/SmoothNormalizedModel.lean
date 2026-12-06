module

public import OggCES.RegularNormalizedModel
public import OggCES.SmoothDedekindCurve
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Smoothness of the glued Fourier curve over its field of definition. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTate

theorem chart_smooth_of_finite {k F : Type} [Field k] [PerfectField k] [Field F] [Algebra k F]
    (a : F) [IsDedekindDomain (normalizedLine k a)] [Module.Finite (line k a) (normalizedLine k a)] :
    AlgebraicGeometry.Smooth (constantProjection k (normalizedAt k {a})) := by
  let : Algebra.FiniteType k (line k a) := (line k a).fg_iff_finiteType.mp
    (Subalgebra.fg_def.mpr ⟨{a},Set.finite_singleton _,rfl⟩)
  let : Algebra (line k a) (normalizedAt k {a}) := (normalizedLine k a).algebra
  let : IsScalarTower k (line k a) (normalizedAt k {a}) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.FiniteType k (normalizedAt k {a}) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k (line k a))
    (inferInstanceAs (Algebra.FiniteType (line k a) (normalizedLine k a)))
  let : IsDedekindDomain (normalizedAt k {a}) := inferInstanceAs (IsDedekindDomain (normalizedLine k a))
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.smooth_algebraMap.mpr (DedekindCurve.smooth k (normalizedAt k {a}))

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0)

theorem chart_smooth (a : field k N hN) (ha : Transcendental k a) :
    AlgebraicGeometry.Smooth (constantProjection k (normalizedAt k {a})) := by
  let := chart_dedekind k N hN a ha
  let := level_chart_finite k N hN a ha
  exact chart_smooth_of_finite a

/-- The finite normalization of the modular-equation field is a smooth curve
over every characteristic-zero field of constants. -/
theorem model_smooth : AlgebraicGeometry.Smooth (modelToConstants k N hN) := by
  let : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  let D := chartDiagram k N hN
  let c := constantCocone k N hN
  apply IsZariskiLocalAtSource.of_openCover (P := @AlgebraicGeometry.Smooth.{0})
    (Scheme.IsLocallyDirected.openCover D)
  intro i
  change AlgebraicGeometry.Smooth (colimit.ι D i ≫ colimit.desc D c)
  rw [colimit.ι_desc c i]
  let a := parameter k N hN
  let h := parameter_transcendental k N hN
  have hi := chart_smooth k N hN a h
  have hj := chart_smooth k N hN a⁻¹ fun t ↦ h (IsAlgebraic.inv_iff.mp t)
  rcases i with (_ | _ | _)
  · have hcomp : c.ι.app WalkingSpan.zero = overlapOpen k a h.ne_zero ≫ c.ι.app WalkingSpan.left :=
      (c.w WalkingSpan.Hom.fst).symm
    rw [hcomp]
    let g := overlapOpen k a h.ne_zero
    let : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (overlapOpen k a h.ne_zero))
    let f : Spec (.of (normalizedLine k a)) ⟶ Spec (.of k) := constantProjection k (firstChart k N hN)
    let : AlgebraicGeometry.Smooth f := hi
    exact inferInstanceAs (AlgebraicGeometry.Smooth (g ≫ f))
  · exact hi
  · exact hj

end OggCES.J0.NormalizedCharts
