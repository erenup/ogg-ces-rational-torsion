/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import OggCES.Vendor.Ihara.Definitions.Def_IharaMennickeCarrier
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_exists_replacement_lowerUnip

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups
theorem Ihara.exists_replacement_lowerUnip (q m : ℕ) [NeZero q] (hmq : Nat.Coprime m q) (X : SL(2, ZAway q))
    (hX : X ∈ principalCongruenceAway m q hmq)
    (A B : ℤ) (u u' v' : ZAway q) (hu'v' : u' * v' = 1)
    (hα : (X : Matrix (Fin 2) (Fin 2) (ZAway q)) 0 0 = algebraMap ℤ (ZAway q) A * u)
    (hβ : (X : Matrix (Fin 2) (Fin 2) (ZAway q)) 0 1 = algebraMap ℤ (ZAway q) B * u') (k : ℤ) :
    ∃ X' : SL(2, ZAway q), X' ∈ principalCongruenceAway m q hmq ∧
      QuotientGroup.mk' (Subgroup.normalClosure
        ({(slToAway q mennickeA) ^ m} : Set SL(2, ZAway q))) X' =
        QuotientGroup.mk' (Subgroup.normalClosure
          ({(slToAway q mennickeA) ^ m} : Set SL(2, ZAway q))) X ∧
      (X' : Matrix (Fin 2) (Fin 2) (ZAway q)) 0 0 =
        algebraMap ℤ (ZAway q) (A + B * (m : ℤ) * k) * u ∧
      (X' : Matrix (Fin 2) (Fin 2) (ZAway q)) 0 1 =
        (X : Matrix (Fin 2) (Fin 2) (ZAway q)) 0 1 := by p2m_exact_reverting @_root_.P2MW.S_Ihara_exists_replacement_lowerUnip.solution
