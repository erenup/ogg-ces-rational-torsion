import OggCES.IntegralModularFunctionField
import OggCES.GeometricGenericFibreMap
import RationalModularFunctions

/-! # Geometric generic pullback equals coefficient extension on the full modular field -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace OggCES.GenericFibre
namespace ModularCurve.JZeroNeronObjectAtP
open IgusaScheme
variable {N p : ℕ} [NeZero N] [Fact p.Prime] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "F₀" => modularFunctionFieldFull N
local notation "Xint" => ModularCurve.IgusaScheme N p
local instance : IsIntegral Xint := IgusaScheme.isIntegral N p

set_option backward.isDefEq.respectTransparency.types false in
/-- The comparison is pinned on the entire field. It carries integral base
scalars to their scheme-theoretic values, and geometric pullback acts on
every rational modular function by the coefficient embedding. -/
theorem LevelModel.exists_fourier_equiv_geometric_pullback (M : LevelModel N p A) :
    ∃ φ : ↥F₀ ≃+* (Xint).functionField,
      (∀ b : chartAlgFin N p, φ (b : F₀) =
        ((Xint).germToFunctionField (finiteChartOpen N p)).hom (finiteChartSection N p b)) ∧
      (∀ r : baseRing p, φ (algebraMap (baseRing p) F₀ r) =
        SemistableModel.baseToFunctionField (igusaTo N p) r) ∧
      ∀ u : F₀, (rationalPullback M.geometricProjection M.geometricProjection_genericPoint).hom (φ u) =
        M.Meta₀.ffEquiv (rationalFunctionHom F₀ u) := by
  obtain ⟨φ,hfin,hbase⟩ := exists_integral_fourier_field_equiv N p
  refine ⟨φ,hfin,hbase,?_⟩
  let m := M.geometricProjection
  let q := rationalPullback m M.geometricProjection_genericPoint
  have := finiteChart_fractionRing N p
  have eqn : q.hom.comp φ.toRingHom = M.Meta₀.ffEquiv.toRingHom.comp (rationalFunctionHom F₀) := by
    apply IsFractionRing.ringHom_ext (A := ↥(chartAlgFin N p))
    intro b
    change q.hom (φ (b : F₀)) = M.Meta₀.ffEquiv (rationalFunctionHom F₀ (b : F₀))
    rw [hfin]
    let U := finiteChartOpen N p
    have η : genericPoint (Xint) ∈ U :=
      ((genericPoint_spec (Xint)).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
    calc
      _ = (M.Meta₀.C.germToFunctionField (m ⁻¹ᵁ U)).hom ((m.app U).hom (finiteChartSection N p b)) :=
        ConcreteCategory.congr_hom (germ_rationalPullback m M.geometricProjection_genericPoint U η) _
      _ = _ := by
        apply M.Meta₀.ffEquiv.symm.injective
        rw [RingEquiv.symm_apply_apply]
        exact Subtype.ext (M.Meta₀_pin b)
  exact fun u ↦ RingHom.congr_fun eqn u

end ModularCurve.JZeroNeronObjectAtP
