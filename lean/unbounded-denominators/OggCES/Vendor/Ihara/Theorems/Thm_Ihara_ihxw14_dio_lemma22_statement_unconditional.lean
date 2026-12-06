/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_ihxw14_dio_lemma22_statement_unconditional

@[expose] public section

set_option autoImplicit false
theorem Ihara.ihxw14_dio_lemma22_statement_unconditional (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∀ m : ℕ, ∀ hmq : Nat.Coprime m q, (q ^ 2 - 1) ∣ m →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ (q ^ 2 - 1)) →
      Ihara.mennickeZ q m hmq = ⊤ := by p2m_exact_reverting @_root_.P2MW.S_Ihara_ihxw14_dio_lemma22_statement_unconditional.solution
