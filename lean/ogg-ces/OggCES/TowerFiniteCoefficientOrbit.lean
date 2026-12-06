import OggCES.MarkedTowerGeneration
import OggCES.FiniteArithmeticFourierOrbit

/-! # Finite coefficient orbits on the full congruence tower -/

noncomputable section
namespace OggCES.J0.CongruenceFourier
open Function
local notation "GalQ" => algebraicConstants ≃ₐ[ℚ] algebraicConstants

/-- The marked generators have rational coefficients. Adjoining them to the j-orbit field
preserves finiteness of the set of coefficient conjugates of each element. -/
theorem finite_full_coefficient_orbit (x : tower) :
    (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ coefficientEquiv σ.toRingEquiv x.val).Finite := by
  let P (z : PuiseuxAmbient) := (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ coefficientEquiv σ.toRingEquiv z).Finite
  have unary {z : PuiseuxAmbient} (hz : P z) (f : PuiseuxAmbient → PuiseuxAmbient) :
      (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ f (coefficientEquiv σ.toRingEquiv z)).Finite :=
    (hz.image f).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩)
  have binary {z y : PuiseuxAmbient} (hz : P z) (hy : P y) (f : PuiseuxAmbient → PuiseuxAmbient → PuiseuxAmbient) :
      (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ f (coefficientEquiv σ.toRingEquiv z) (coefficientEquiv σ.toRingEquiv y)).Finite :=
    ((hz.prod hy).image (fun p ↦ f p.1 p.2)).subset (by
      rintro _ ⟨σ, rfl⟩
      exact ⟨(coefficientEquiv σ.toRingEquiv z, coefficientEquiv σ.toRingEquiv y),
        ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩⟩, rfl⟩)
  obtain ⟨x, hx⟩ := x
  rw [tower_generation] at hx
  apply Subfield.closure_induction (p := fun z _ ↦ P z) _ _ _ _ _ _ hx
  · rintro _ (hz | hz)
    · exact finite_all_conjugates hz
    · obtain ⟨m, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
      change (Set.range fun σ : ℂ ≃ₐ[ℚ] ℂ ↦ coefficientEquiv σ.toRingEquiv y.val).Finite
      simp only [principalMarks_fixed hy]
      exact Set.finite_singleton _ |>.subset (by rintro _ ⟨_, rfl⟩; rfl)
  · simp [P]
  · intro z y _ _ hz hy
    simpa only [P, map_add] using binary hz hy (· + ·)
  · intro z _ hz
    simpa only [P, map_neg] using unary hz Neg.neg
  · intro z _ hz
    simpa only [P, map_inv₀] using unary hz Inv.inv
  · intro z y _ _ hz hy
    simpa only [P, map_mul] using binary hz hy (· * ·)

theorem finite_tower_galois_orbit (x : tower) : (Set.range fun σ : GalQ ↦ towerGalois σ x).Finite := by
  have h : (Set.range fun σ : GalQ ↦ (towerGalois σ x).val).Finite :=
    (finite_full_coefficient_orbit x).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨complexLift σ, rfl⟩)
  rw [Set.range_comp' Subtype.val] at h
  exact h.of_finite_image Subtype.val_injective.injOn

local instance : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
local instance : Normal ℚ algebraicConstants := IsAlgClosure.normal _ _

/-- Restrict a complex coefficient automorphism to the algebraic constants of the tower. -/
def coefficientRestriction (σ : ℂ ≃+* ℂ) : GalQ := σ.toRatAlgEquiv.restrictNormal algebraicConstants

theorem coefficient_restriction_apply (σ : ℂ ≃+* ℂ) (a : algebraicConstants) :
    (coefficientRestriction σ a : ℂ) = σ a := σ.toRatAlgEquiv.restrictNormal_commutes _ a

theorem tower_galois_restriction (σ : ℂ ≃+* ℂ) (x : tower) :
    (towerGalois (coefficientRestriction σ) x).val = coefficientEquiv σ x.val := by
  ext q
  exact (congrArg Subtype.val (towerGalois_coeff (coefficientRestriction σ) x q)).trans
    (coefficient_restriction_apply σ (towerCoefficient x q))

theorem rational_coefficients_of_galois_fixed {x : tower} (fix : ∀ σ : GalQ, towerGalois σ x = x)
    (σ : ℂ ≃+* ℂ) : coefficientEquiv σ x.val = x.val :=
  (tower_galois_restriction σ x).symm.trans (congrArg Subtype.val (fix _))

end OggCES.J0.CongruenceFourier

