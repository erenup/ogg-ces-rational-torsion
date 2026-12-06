/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_mennickeLemma21

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups
theorem Ihara.mennickeLemma21 (q m : ℕ) [NeZero q] (hmq : Nat.Coprime m q) :
    Ihara.MennickeLemma21 q m hmq := by p2m_exact_reverting @_root_.P2MW.S_Ihara_mennickeLemma21.solution
