import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-! # Cubic characters of the integral modular group

The two Bruhat cells give a formula over `ZMod 3`. Evaluating at the
translation then parametrizes all cubic characters of the integral group.
We use additive exponents of third roots of unity. -/

namespace OggCES.J0.CubicCharacter

open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

abbrev Exponents := Multiplicative (ZMod 3)

private def entryValue (a b c d : ZMod 3) : ZMod 3 :=
  if c = 0 then b * d else (a + d) * c

private theorem entryValue_mul :
    ∀ a b c d a' b' c' d' : ZMod 3, a*d-b*c = 1 → a'*d'-b'*c' = 1 →
      entryValue (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') =
        entryValue a b c d + entryValue a' b' c' d' := by
  decide +kernel

/-- The quotient of the finite modular group at 3, normalized to take
the exponent 1 on the translation. -/
def finiteCharacter : SL(2, ZMod 3) →* Exponents where
  toFun g := Multiplicative.ofAdd (entryValue (g 0 0) (g 0 1) (g 1 0) (g 1 1))
  map_one' := rfl
  map_mul' g h := by
    have hg := (det_fin_two g.val).symm.trans g.property
    have hh := (det_fin_two h.val).symm.trans h.property
    change entryValue _ _ _ _ = entryValue _ _ _ _ + entryValue _ _ _ _
    simpa only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two] using
      entryValue_mul _ _ _ _ _ _ _ _ hg hh

/-- Pull back the finite character along reduction modulo 3. -/
def modularCharacter : SL(2, ℤ) →* Exponents :=
  finiteCharacter.comp (SpecialLinearGroup.map (Int.castRingHom (ZMod 3)))

theorem modularCharacter_apply (g : SL(2, ℤ)) :
    (modularCharacter g).toAdd =
      if (g 1 0 : ZMod 3) = 0 then (g 0 1 : ZMod 3) * g 1 1
      else ((g 0 0 : ZMod 3) + g 1 1) * g 1 0 := rfl

@[simp] theorem modularCharacter_T : (modularCharacter T).toAdd = 1 := rfl

@[simp] theorem modularCharacter_S : (modularCharacter S).toAdd = 0 := rfl

theorem modularCharacter_principal {g : SL(2, ℤ)} (hg : g ∈ Gamma 3) :
    modularCharacter g = 1 := by
  change finiteCharacter _ = 1
  rw [Gamma_mem'.mp hg, map_one]

/-- Multiply the exponent of a character by a scalar in the prime field. -/
def scale {G : Type*} [Group G] (t : ZMod 3) (χ : G →* Exponents) : G →* Exponents where
  toFun g := Multiplicative.ofAdd (t * (χ g).toAdd)
  map_one' := by change t * (χ 1).toAdd = 0; simp
  map_mul' g h := by
    change t * (χ (g*h)).toAdd = t * (χ g).toAdd + t * (χ h).toAdd
    rw [map_mul, toAdd_mul, mul_add]

private theorem value_S (χ : SL(2, ℤ) →* Exponents) : (χ S).toAdd = 0 := by
  have rel : (S*S)*(S*S) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := congrArg (fun g ↦ (χ g).toAdd) rel
  simp only [map_mul, toAdd_mul, map_one, toAdd_one] at h
  revert h
  generalize (χ S).toAdd = u
  exact (by decide : ∀ u : ZMod 3, u+u+(u+u) = 0 → u = 0) u

/-- All cubic characters of the integral modular group factor through
reduction modulo 3 and are determined by the translation. -/
theorem modular_eq_scale (χ : SL(2, ℤ) →* Exponents) :
    χ = scale (χ T).toAdd modularCharacter := by
  apply MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators
  rintro g (rfl | hg)
  · apply Multiplicative.toAdd.injective
    change (χ S).toAdd = _ * (modularCharacter S).toAdd
    rw [value_S, modularCharacter_S, mul_zero]
  · obtain rfl := Set.mem_singleton_iff.mp hg
    apply Multiplicative.toAdd.injective
    change (χ T).toAdd = _ * (modularCharacter T).toAdd
    rw [modularCharacter_T, mul_one]
    rfl

/-- Evaluation at the translation identifies the character set with
the field of three elements. -/
def modularEquiv : (SL(2, ℤ) →* Exponents) ≃ ZMod 3 where
  toFun χ := (χ T).toAdd
  invFun t := scale t modularCharacter
  left_inv χ := (modular_eq_scale χ).symm
  right_inv t := by change t * (modularCharacter T).toAdd = t; simp

theorem modular_trivial_on_principal (χ : SL(2, ℤ) →* Exponents) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma 3) : χ g = 1 := by
  conv_lhs => rw [modular_eq_scale χ]
  change Multiplicative.ofAdd (_ * (modularCharacter g).toAdd) = 1
  rw [modularCharacter_principal hg, toAdd_one, mul_zero]
  rfl

end OggCES.J0.CubicCharacter
