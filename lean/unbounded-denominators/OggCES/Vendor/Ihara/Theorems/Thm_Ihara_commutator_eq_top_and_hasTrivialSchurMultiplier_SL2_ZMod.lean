/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import OggCES.Vendor.Ihara.Definitions.Def_SchurMultiplierTrivial
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_commutator_eq_top_and_hasTrivialSchurMultiplier_SL2_ZMod

@[expose] public section

open scoped MatrixGroups
theorem Ihara.commutator_eq_top_and_hasTrivialSchurMultiplier_SL2_ZMod
    (hP1 : ∀ p n : ℕ, p.Prime → 5 ≤ p → n ≠ 0 → commutator (SL(2, ZMod (p ^ n))) = ⊤)
    (hP2 : ∀ p n : ℕ, p.Prime → 5 ≤ p → n ≠ 0 →
      Ihara.HasTrivialSchurMultiplier (SL(2, ZMod (p ^ n))))
    (m : ℕ) (hm : ∀ p : ℕ, p.Prime → p ∣ m → 5 ≤ p) :
    commutator (SL(2, ZMod m)) = ⊤ ∧ Ihara.HasTrivialSchurMultiplier (SL(2, ZMod m)) := by p2m_exact_reverting @_root_.P2MW.S_Ihara_commutator_eq_top_and_hasTrivialSchurMultiplier_SL2_ZMod.solution
