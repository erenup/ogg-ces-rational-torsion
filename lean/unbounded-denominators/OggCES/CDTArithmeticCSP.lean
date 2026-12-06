module

public import OggCES.CDTIharaCongruence
public import OggCES.Vendor.Ihara.Theorems.Thm_Ihara_exists_principalCongruenceAway_le_of_finiteIndex

/-! The congruence subgroup property of SL₂(ℤ[1/p]) for the arithmetic
reduction maps used by CDT. -/

@[expose] public section

namespace OggCES.CDT.Ihara

open scoped MatrixGroups

/-- Every finite-index subgroup of the full S-arithmetic group contains a
principal congruence subgroup of positive level prime to the inverted prime. -/
theorem arithmeticCSP {p : ℕ} [Fact p.Prime] (K : Subgroup SL(2, localized p)) [K.FiniteIndex] :
    ∃ m : ℕ, 0 < m ∧ ∃ h : p.Coprime m, (arithmeticReduction h).ker ≤ K := by
  obtain ⟨m, hm, hpos, hK⟩ :=
    _root_.Ihara.exists_principalCongruenceAway_le_of_finiteIndex (Fact.out : p.Prime) K
  exact ⟨m, Nat.pos_of_ne_zero hpos, hm.symm, hK⟩

end OggCES.CDT.Ihara
