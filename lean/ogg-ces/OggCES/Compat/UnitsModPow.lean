/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Units modulo powers

This is the part of mathlib's quotient-of-units API needed for Kummer descent
in the Lean 4.33 modular-curve project. The original file belongs to mathlib
at commit 5d3d31c50c7b58ed18150f0b58034c12cf3c6afa.
-/

/-- The units of a commutative monoid modulo their `n`-th powers. -/
abbrev Units.ModPow (α : Type*) [CommMonoid α] (n : ℕ) :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range

namespace Units.ModPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {n : ℕ}
open QuotientGroup

lemma mk_eq_one_iff {u : αˣ} : (u : ModPow α n) = 1 ↔ ∃ w : αˣ, u = w ^ n := by
  simp [eq_comm (a := u)]

lemma mk_eq_mk_iff {u v : αˣ} : (u : ModPow α n) = v ↔ ∃ w : αˣ, u = v * w ^ n := by
  simp [eq_comm (a := (u : ModPow α n)), QuotientGroup.eq, _root_.eq_inv_mul_iff_mul_eq,
    eq_comm (a := u)]

@[simp]
lemma pow_eq_one (m : ModPow α n) : m ^ n = 1 :=
  QuotientGroup.induction_on m fun u ↦ (mk_pow ..).symm.trans (mk_eq_one_iff.mpr ⟨u, rfl⟩)

def map (φ : α →* β) (n : ℕ) : ModPow α n →* ModPow β n :=
  QuotientGroup.map _ _ (Units.map φ) fun _ ⟨u, hu⟩ ↦ ⟨Units.map φ u, hu ▸ by simp⟩

@[simp]
lemma map_mk (φ : α →* β) (n : ℕ) (u : αˣ) : map φ n u = (Units.map φ u : ModPow β n) :=
  rfl

@[simp]
lemma map_id (n : ℕ) : map (MonoidHom.id α) n = MonoidHom.id (ModPow α n) := by
  ext
  simp

lemma map_comp {γ : Type*} [CommMonoid γ] (ψ : β →* γ) (φ : α →* β) (n : ℕ) :
    map (ψ.comp φ) n = (map ψ n).comp (map φ n) := by
  ext
  simp

lemma map_map {γ : Type*} [CommMonoid γ] (ψ : β →* γ) (φ : α →* β) {n : ℕ} (x : ModPow α n) :
    map ψ n (map φ n x) = map (ψ.comp φ) n x := by
  simp [map_comp]

end Units.ModPow
