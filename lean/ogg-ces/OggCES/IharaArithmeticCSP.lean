/-
SPDX-License-Identifier: Apache-2.0
-/
import Theorems.Thm_Ihara_exists_principalCongruenceAway_le_of_finiteIndex

/-!
# Principal congruence subgroups in the Ihara argument

We express the congruence subgroup theorem for SL₂(ℤ[1/p]) using the
reduction map on localized coefficients that occurs in the CDT argument.
-/

noncomputable section

namespace OggCES.CDT.Ihara

open scoped MatrixGroups

/-- The coefficient ring ℤ[1/p]. -/
abbrev localized (p : ℕ) := Localization.Away (p : ℤ)

/-- Reduction modulo a positive or zero modulus coprime to the inverted prime. -/
def reduceAway {p N : ℕ} (cop : p.Coprime N) : localized p →+* ZMod N :=
  IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom (ZMod N))
    (by simpa using (ZMod.isUnit_iff_coprime p N).mpr cop)

/-- Reduction modulo N on special linear matrices over ℤ[1/p]. -/
abbrev arithmeticReduction {p N : ℕ} (cop : p.Coprime N) :
    SL(2, localized p) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (reduceAway cop)

/-- A finite-index subgroup contains the kernel of reduction at some
positive modulus coprime to the inverted prime. -/
theorem arithmeticCSP {p : ℕ} [Fact p.Prime] (K : Subgroup SL(2, localized p)) [K.FiniteIndex] :
    ∃ m : ℕ, 0 < m ∧ ∃ h : p.Coprime m, (arithmeticReduction h).ker ≤ K := by
  obtain ⟨m, hm, hpos, hK⟩ :=
    _root_.Ihara.exists_principalCongruenceAway_le_of_finiteIndex (Fact.out : p.Prime) K
  exact ⟨m, Nat.pos_of_ne_zero hpos, hm.symm, hK⟩

end OggCES.CDT.Ihara
