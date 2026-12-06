/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_exists_principalCongruenceAway_le_of_finiteIndex

@[expose] public section

set_option autoImplicit false

theorem Ihara.exists_principalCongruenceAway_le_of_finiteIndex {q : ℕ} (hq : q.Prime)
    (K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (Ihara.ZAway q))) [K.FiniteIndex] :
    ∃ (M : ℕ) (hMq : Nat.Coprime M q), M ≠ 0 ∧ Ihara.principalCongruenceAway M q hMq ≤ K := by p2m_exact_reverting @_root_.P2MW.S_Ihara_exists_principalCongruenceAway_le_of_finiteIndex.solution
