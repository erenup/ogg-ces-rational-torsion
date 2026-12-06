/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_mennickeQ_le_commutator_sup_mennickeQ_mul

@[expose] public section

open scoped MatrixGroups
theorem Ihara.mennickeQ_le_commutator_sup_mennickeQ_mul (q : ℕ) [NeZero q] (m' m'' : ℕ) [NeZero m']
    [NeZero m''] (hcop : Nat.Coprime m' m'') (hm'q : Nat.Coprime m' q) (hm''q : Nat.Coprime m'' q)
    (hmq : Nat.Coprime (m' * m'') q) (hm'n : Nat.Coprime m' (q ^ 2 - 1)) (hsat : q ^ 2 - 1 ∣ m'') :
    Ihara.mennickeQ q m'' ≤ ⁅Ihara.mennickeQ q m'', Ihara.mennickeQ q m''⁆ ⊔ Ihara.mennickeQ q (m' * m'') := by p2m_exact_reverting @_root_.P2MW.S_Ihara_mennickeQ_le_commutator_sup_mennickeQ_mul.solution
