/- Adapted from a public Lean 4 formalization of Fermat's Last Theorem (Apache License 2.0)
and ported to Lean 4.37; see LICENSE, NOTICE, ATTRIBUTION.md and PORT.md in this folder. -/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.ZMod.Basic
public import OggCES.Vendor.Ihara.Definitions.Def_SchurMultiplierTrivial
public meta import OggCES.Vendor.Ihara.P2M.Util
public import OggCES.Vendor.Ihara.P2M.Sol.S_Ihara_hasTrivialSchurMultiplier_SL2_ZMod_odd_prime_pow

@[expose] public section

open scoped MatrixGroups

theorem Ihara.hasTrivialSchurMultiplier_SL2_ZMod_odd_prime_pow {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (n : ℕ) : Ihara.HasTrivialSchurMultiplier (SL(2, ZMod (q ^ n))) := by p2m_exact_reverting @_root_.P2MW.S_Ihara_hasTrivialSchurMultiplier_SL2_ZMod_odd_prime_pow.solution
