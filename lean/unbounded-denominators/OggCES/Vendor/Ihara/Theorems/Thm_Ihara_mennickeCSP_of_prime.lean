/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_mennickeCSP_of_prime

@[expose] public section

set_option autoImplicit false

theorem Ihara.mennickeCSP_of_prime (q : ℕ) (hq : q.Prime) (N : ℕ) (hNq : Nat.Coprime N q) :
    Ihara.MennickeCSP N q hNq := by p2m_exact_reverting @_root_.P2MW.S_Ihara_mennickeCSP_of_prime.solution
