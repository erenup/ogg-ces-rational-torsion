import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.Ring

/-! Normalizing the affine coordinate ring commutes with restricting to its principal open. -/

noncomputable section

namespace OggCES.J0.NormalizedCharts

open scoped Polynomial
open Polynomial

variable (k : Type*) [CommRing k] {F : Type*} [Field F] [Algebra k F]

def line (a : F) : Subalgebra k F := Algebra.adjoin k {a}
def torus (a : F) : Subalgebra k F := Algebra.adjoin k {a,a⁻¹}

theorem torus_inv (a : F) : torus k a⁻¹ = torus k a := by
  simp only [torus, inv_inv, Set.pair_comm]

def coordinate (a : F) : line k a := ⟨a,Algebra.self_mem_adjoin_singleton k a⟩

theorem line_le_torus (a : F) : line k a ≤ torus k a :=
  Algebra.adjoin_mono (by simp)

local instance lineToTorus (a : F) : Algebra (line k a) (torus k a) :=
  (Subalgebra.inclusion (line_le_torus k a)).toAlgebra

local instance torusTower (a : F) : IsScalarTower (line k a) (torus k a) F :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem clear_powers (a : F) (ha : a ≠ 0) {t : F} (ht : t ∈ torus k a) :
    ∃ n : ℕ, t * a ^ n ∈ line k a := by
  have h : a ∈ line k a := (coordinate k a).property
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0, by simpa⟩
    · obtain rfl : x = _ := hx
      exact ⟨1, by simp [ha]⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show (x+y)*a^(n+m) = (x*a^n)*a^m + (y*a^m)*a^n by rw [pow_add]; ring]
    exact (line k a).add_mem ((line k a).mul_mem hn ((line k a).pow_mem h m))
      ((line k a).mul_mem hm ((line k a).pow_mem h n))
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n + m, ?_⟩
    rw [show (x*y)*a^(n+m) = (x*a^n)*(y*a^m) by rw [pow_add]; ring]
    exact (line k a).mul_mem hn hm

set_option maxHeartbeats 700000 in
/-- The Laurent-coordinate ring in the common field is the localization of
the affine-coordinate ring at its parameter. -/
theorem torus_away (a : F) (ha : a ≠ 0) : IsLocalization.Away (coordinate k a) (torus k a) := by
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, Algebra.subset_adjoin (by simp)⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ ha)
  · intro t
    obtain ⟨n,hn⟩ := clear_powers k a ha t.property
    exact ⟨n, ⟨_,hn⟩,rfl⟩
  · intro x y e
    exact ⟨0, congrArg (fun z : line k a ↦ (coordinate k a)^0 * z) (Subtype.ext (congrArg (fun z : torus k a ↦ z.val) e))⟩

abbrev normalizedLine (a : F) := integralClosure (line k a) F
abbrev normalizedTorus (a : F) := integralClosure (torus k a) F

def normalizedCoordinate (a : F) : normalizedLine k a := algebraMap _ _ (coordinate k a)

local instance normalizedAlgebra (a : F) : Algebra (normalizedLine k a) (normalizedTorus k a) :=
  ((normalizedLine k a).toSubring.subtype.codRestrict _ (fun x ↦ x.property.tower_top)).toAlgebra

set_option maxHeartbeats 700000 in
/-- Normalizing before restricting to the principal open gives the same
coordinate ring as normalizing the common Laurent chart. -/
theorem normalized_away (a : F) (ha : a ≠ 0) :
    IsLocalization.Away (normalizedCoordinate k a) (normalizedTorus k a) := by
  let := torus_away k a ha
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨algebraMap (torus k a) (normalizedTorus k a)
      ⟨a⁻¹,Algebra.subset_adjoin (by simp)⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ ha)
  · intro t
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Rₘ := torus k a) (Submonoid.powers (coordinate k a)) t.val t.property
    obtain ⟨n,hn⟩ := m.property
    refine ⟨n, ⟨_,hm⟩, ?_⟩
    apply Subtype.ext
    change t.val * a ^ n = m.val.val * t.val
    rw [← hn]
    exact mul_comm _ _
  · intro x y e
    exact ⟨0, congrArg (fun z : normalizedLine k a ↦ (normalizedCoordinate k a)^0 * z)
      (Subtype.ext (congrArg (fun z : normalizedTorus k a ↦ z.val) e))⟩

end OggCES.J0.NormalizedCharts
