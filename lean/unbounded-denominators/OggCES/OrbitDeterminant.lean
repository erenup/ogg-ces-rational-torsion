module

public import OggCES.OrbitTowerSlash
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! The cyclotomic character of the absolute Galois group at every
positive modulus, and its action on the actual parabolic Fourier phases. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

local instance (n : ℕ+) : NeZero (n:ℕ) := ⟨n.property.ne'⟩

def algebraicPhase (n : ℕ+) : algebraicConstants :=
  ⟨RationalTranslation.phase n, mem_algebraicClosure_iff.mpr
    (((RationalTranslation.phase_primitive (r := (n:ℕ)) n.property).isIntegral n.property).tower_top (A := ℚ)).isAlgebraic⟩

theorem algebraicPhase_primitive (n : ℕ+) : IsPrimitiveRoot (algebraicPhase n) n :=
  (RationalTranslation.phase_primitive (r := (n:ℕ)) n.property).of_map_of_injective
    (f := algebraicConstants.val) Subtype.val_injective

def levelDeterminant (n : ℕ+) : (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (ZMod n)ˣ :=
  (algebraicPhase_primitive n).autToPow ℚ

theorem levelDeterminant_complex (n : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    levelDeterminant n σ = (RationalTranslation.phase_primitive (r := (n:ℕ)) n.property).autToPow ℚ (complexLift σ) := by
  apply Units.ext
  apply ZMod.val_injective
  apply (RationalTranslation.phase_primitive (r := (n:ℕ)) n.property).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [IsPrimitiveRoot.autToPow_spec]
  change _ = complexLift σ (algebraicPhase n)
  rw [complexLift_agrees]
  exact congrArg (algebraicConstants.val) ((algebraicPhase_primitive n).autToPow_spec ℚ σ)

/-- Divisibility projections on the entire determinant system. -/
theorem levelDeterminant_compatible {m n : ℕ+} (h : (n:ℕ) ∣ (m:ℕ))
    (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    ZMod.unitsMap h (levelDeterminant m σ) = levelDeterminant n σ := by
  let D := levelDeterminant m σ
  have cmp (w : ℕ+) : levelDeterminant w σ =
      modularCyclotomicCharacter algebraicConstants (algebraicPhase_primitive w).card_rootsOfUnity σ.toRingEquiv :=
    (algebraicPhase_primitive w).autToPow_eq_modularCyclotomicCharacter _ _ σ
  rw [cmp n]
  apply Units.ext
  apply modularCyclotomicCharacter.unique
  intro t ht
  have hm := modularCyclotomicCharacter.spec algebraicConstants (algebraicPhase_primitive m).card_rootsOfUnity
    σ.toRingEquiv (rootsOfUnity_le_of_dvd h ht)
  rw [← cmp m] at hm
  rw [hm]
  apply pow_eq_pow_of_modEq _ ((mem_rootsOfUnity' _ _).mp ht)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [ZMod.natCast_zmod_val]
  change ((D.val.val:ℕ) : ZMod n) = ZMod.castHom h (ZMod n) D.val
  calc
    _ = ZMod.castHom h (ZMod n) (D.val.val : ZMod m) := (map_natCast ..).symm
    _ = _ := by rw [ZMod.natCast_zmod_val]

/-- The determinant of an absolute Galois element gives the exponent on
each width of the actual parabolic action, independently of its complex lift. -/
theorem orbit_phase_determinant (n : ℕ+) (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants)
    (χ : cuspCharacters) (k : ℕ) :
    (galoisCharacter (complexLift σ).toRingEquiv χ).val (Multiplicative.ofAdd ((k:ℚ)/n)) =
      χ.val (Multiplicative.ofAdd ((k:ℚ)/n)) ^ (levelDeterminant n σ).val.val := by
  rw [levelDeterminant_complex]
  exact galoisCharacter_cyclotomic (complexLift σ) χ n.property k

end OggCES.J0.CongruenceFourier

