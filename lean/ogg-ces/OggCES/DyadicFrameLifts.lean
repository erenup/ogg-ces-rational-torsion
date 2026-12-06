import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Ring

/-! # Lifting a prescribed frame along the special fibre of an affine chart -/

noncomputable section
open TensorProduct
open scoped TensorProduct
namespace OggCES.DyadicPicard

/-- A frame change prescribed on a principal closed fibre lifts to a unit on
a single affine neighbourhood of that entire fibre. -/
theorem exists_unit_lift_near_closed_fibre {R : Type*} [CommRing R] (d : R)
    (v : (R ⧸ Ideal.span {d})ˣ) :
    ∃ s : R, Ideal.Quotient.mk (Ideal.span {d}) s = (v : R ⧸ Ideal.span {d}) ∧
      (∀ x : PrimeSpectrum R, d ∈ x.asIdeal → x ∈ PrimeSpectrum.basicOpen s) ∧
      IsUnit (algebraMap R (Localization.Away s) s) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (v : R ⧸ Ideal.span {d})
  refine ⟨s, hs, ?_, IsLocalization.Away.algebraMap_isUnit s⟩
  intro x hx
  apply (PrimeSpectrum.mem_basicOpen s x).mpr
  intro hx'
  have le : Ideal.span {d} ≤ x.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have uv := v.isUnit.map (Ideal.Quotient.factor le)
  rw [← hs, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx'] at uv
  exact not_isUnit_zero uv

/-- The coefficient of a square trivialization in a basis of a free line is a unit. -/
theorem isUnit_square_frame {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : R ≃ₗ[R] M) (φ : M ⊗[R] M ≃ₗ[R] R) :
    IsUnit (φ (e 1 ⊗ₜ[R] e 1)) := by
  let t := ((TensorProduct.lid R R).symm.trans (TensorProduct.congr e e)).trans φ
  have h : t 1 = φ (e 1 ⊗ₜ[R] e 1) := by simp [t]
  have hb : t.symm 1 * t 1 = 1 := by
    calc
      _ = t (t.symm 1 • (1:R)) := (t.map_smul _ _).symm
      _ = 1 := by simp
  exact h ▸ (isUnit_iff_exists_inv.mpr ⟨t.symm 1, mul_comm (t 1) _ ▸ hb⟩)

/-- Local square-trivialization coefficients transform by the square of the
frame change. With coincident frames modulo two, this is exactly the overlap
formula needed to glue their reductions modulo four. -/
theorem square_change_of_frames {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M ⊗[R] M →ₗ[R] R) (m n : M) (t : R) (eqn : m = t • n) :
    φ (m ⊗ₜ[R] m) = t^2 * φ (n ⊗ₜ[R] n) := by
  rw [eqn, TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul, pow_two]

/-- If two local frames have the same reduction, their transition has the
form 1+2a on the original affine overlap. -/
theorem unit_change_of_frames_mod_two {R : Type*} [CommRing R] (t : Rˣ)
    (same : Ideal.Quotient.mk (Ideal.span {(2:R)}) t = 1) :
    ∃ a : R, (t:R) = 1+2*a := by
  have he : Ideal.Quotient.mk (Ideal.span {(2:R)}) t = Ideal.Quotient.mk _ 1 := by simpa using same
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  exact ⟨a, by rw [← ha]; ring⟩

end OggCES.DyadicPicard

