import OggCES.UpstreamDivisorComparison
import OggCES.UpstreamModularDegeneracy

/-!
# Tate disc places on the base change of the modular function field

On the punctured Tate disc, each parameter has a unique centre on the affine
normalization of the modular curve. The normalized order at the resulting
function-field place agrees with the order of the meromorphic germ.
-/

section

noncomputable section

namespace OggCES.J0.UpstreamModular

open AlgebraicCurve CompactChart GlobalTate IsDedekindDomain ModularCurve

attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable NormalizedCharts.constantTower

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
  [CharZero L] (N : ℕ) [NeZero N]

local notation "Fₙ" => laurentBaseChange L (modularFunctionFieldFull N)
local notation "G" => GlobalTate.field L N (NeZero.ne N)

/-- Expansion as a germ at a specified point of the open Tate disc. -/
def tateGerm (β : L) (hβ : ‖β‖ < 1) : Fₙ →ₐ[L] DiscCenter.germs β :=
  (LevelBaseChange.realization p L N (NeZero.ne N) β hβ).comp (fieldEquiv L N).toAlgHom

/-- On a rational Fourier fraction, evaluation through the base-changed field
is the germ of the original fraction in its integral Fourier coordinates. -/
theorem tateGerm_rationalFunction (β : L) (hβ : ‖β‖ < 1) (f : IntegralFourier.jField N) :
    tateGerm p L N β hβ ((fieldEquiv L N).symm
        (FourierGalois.rationalInclusion L N (NeZero.ne N) (FourierDivisor.function (NeZero.ne N) f))) =
      PadicDisc.integralGerm p L β hβ f.val := by
  change LevelBaseChange.realization p L N (NeZero.ne N) β hβ ((fieldEquiv L N) ((fieldEquiv L N).symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact FourierDivisor.rationalGerm_function p L (NeZero.ne N) β hβ f

/-- The affine centre computes the valuation of every function in the
scalar-extended modular function field at this disc parameter. -/
theorem existsUnique_tateGerm_center (β : L) (nz : β ≠ 0) (hβ : ‖β‖ < 1) :
    ∃! v : HeightOneSpectrum (affineRing L N (NeZero.ne N)), ∀ f : Fₙ,
      DiscCenter.germValuation β (tateGerm p L N β hβ f) = v.valuation G (fieldEquiv L N f) := by
  obtain ⟨v, eqn, unique⟩ := unique_center p L N (NeZero.ne N) β nz hβ
  refine ⟨v, fun f ↦ DFunLike.congr_fun eqn (fieldEquiv L N f), ?_⟩
  intro w hw
  apply unique
  ext x
  obtain ⟨f, rfl⟩ := (fieldEquiv L N).surjective x
  exact hw f

private theorem exists_place_of_field_eq {k E : Type} [Field k] [Field E] [Algebra k E]
    {A B : IntermediateField k E} (h : A = B) (v : Place k B) :
    ∃ w : Place k A, ∀ x : A, w.ord x = v.ord (IntermediateField.equivOfEq h x) := by
  subst B
  exact ⟨v, fun _ ↦ rfl⟩

/-- The analytic order at any nonzero disc parameter is the normalized order
at a place of the genuine base-changed level field, simultaneously for every
function on that field. -/
theorem exists_place_tateGerm_order (β : L) (nz : β ≠ 0) (hβ : ‖β‖ < 1) :
    ∃ w : Place L Fₙ, ∀ f : Fₙ, w.ord f =
      -WithZero.log (DiscCenter.germValuation β (tateGerm p L N β hβ f)) := by
  obtain ⟨v, hv, _⟩ := existsUnique_tateGerm_center p L N β nz hβ
  obtain ⟨V, hV⟩ : ∃ V : Place L G, center (NeZero.ne N) V = point false L N (NeZero.ne N) v :=
    ⟨_, chart_center (NeZero.ne N) false v⟩
  obtain ⟨w, hw⟩ := exists_place_of_field_eq (geometric_field L N) V
  refine ⟨w, fun f ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  let u := Units.mk0 (fieldEquiv L N f) ((map_ne_zero _).mpr hf)
  have order := center_order (k := L) (NeZero.ne N) V u
  rw [hV] at order
  have chart := CompactChart.principal_order false L N (NeZero.ne N) u v
  exact (hw f).trans (order.trans (chart.trans (congrArg (fun z ↦ -WithZero.log z) (hv f)).symm))

/-- Divisibility of a principal divisor on the base-changed curve gives the
same divisibility of the orders throughout the punctured Tate disc. -/
theorem dvd_tateGerm_order_of_places (n : ℤ) (f : Fₙ) (hf : ∀ w : Place L Fₙ, n ∣ w.ord f)
    (β : L) (nz : β ≠ 0) (hβ : ‖β‖ < 1) :
    n ∣ -WithZero.log (DiscCenter.germValuation β (tateGerm p L N β hβ f)) := by
  obtain ⟨w, hw⟩ := exists_place_tateGerm_order p L N β nz hβ
  exact hw f ▸ hf w

end OggCES.J0.UpstreamModular
