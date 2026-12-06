/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_normalClosure_mennickeA_eq_top

@[expose] public section

open scoped MatrixGroups

theorem Ihara.normalClosure_mennickeA_eq_top (q : ℕ) [NeZero q] :
    Subgroup.normalClosure
        ({Ihara.slToAway q Ihara.mennickeA} : Set SL(2, Ihara.ZAway q)) = ⊤ := by p2m_exact_reverting @_root_.P2MW.S_Ihara_normalClosure_mennickeA_eq_top.solution
