/-
SPDX-License-Identifier: Apache-2.0
-/
import Theorems.Thm_ModularCurve_qExpand_jqModC_eq_pow_unconditional
import Theorems.Thm_ModularCurve_finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The degree of the modular Fourier field in residue characteristic

In characteristic `p`, every generator indexed by `p * d` is a Frobenius
power of the generator indexed by `d`. The field seen at the Fourier cusp
therefore has degree `dedekindPsi (ordCompl[p] N)` over the j-line.
-/

namespace ModularCurve

open IntermediateField

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- Removing one factor of the characteristic leaves the Fourier field unchanged. -/
theorem modularFunctionFieldFullC_char_mul (N : ℕ) [NeZero N] :
    modularFunctionFieldFullC K (p * N) = modularFunctionFieldFullC K N := by
  have hp : p.Prime := Fact.out
  refine le_antisymm ?_ (full_degeneracyC_le K (dvd_mul_left N p))
  rw [modularFunctionFieldFullC, adjoin_le_iff]
  rintro _ ⟨d, hd, hdvd, rfl⟩
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    have : NeZero e := ⟨fun he => hd.out (by simp [he])⟩
    have heN : e ∣ N := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
    have sameExpansion {u v : ℕ} [NeZero u] [NeZero v] (h : u = v) :
        qExpand K u (jqModC K) = qExpand K v (jqModC K) := by
      subst v
      rfl
    rw [sameExpansion (mul_comm p e), ← qExpand_qExpand,
      qExpand_jqModC_eq_pow_unconditional K, map_pow]
    exact pow_mem (jqModCd_mem_full K N heN) p
  · exact jqModCd_mem_full K N ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd)

/-- The field of special Fourier expansions only depends on the prime-to-characteristic level. -/
theorem modularFunctionFieldFullC_char_pow_mul (a N : ℕ) [NeZero N] :
    modularFunctionFieldFullC K (p ^ a * N) = modularFunctionFieldFullC K N := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, modularFunctionFieldFullC_char_mul K p, ih]

/-- The exact degree over the j-line for every positive level in characteristic `p`. -/
theorem finrank_fullC_eq_dedekindPsi_ordCompl (N : ℕ) [NeZero N] :
    Module.finrank (adjoin K ({⟨jqModC K, jqModC_mem_full K N⟩} :
      Set (modularFunctionFieldFullC K N))) (modularFunctionFieldFullC K N) =
        dedekindPsi (ordCompl[p] N) := by
  let M := ordCompl[p] N
  have : NeZero M := ⟨(Nat.ordCompl_pos p (NeZero.ne N)).ne'⟩
  have eq : modularFunctionFieldFullC K N = modularFunctionFieldFullC K M := by
    calc
      _ = modularFunctionFieldFullC K (p ^ N.factorization p * M) :=
        congrArg (modularFunctionFieldFullC K) (Nat.ordProj_mul_ordCompl_eq_self N p).symm
      _ = _ := modularFunctionFieldFullC_char_pow_mul K p _ M
  have congrDegree {S T : IntermediateField K (LaurentSeries K)} (h : S = T)
      (hs : jqModC K ∈ S) (ht : jqModC K ∈ T) :
      Module.finrank (adjoin K ({⟨jqModC K, hs⟩} : Set S)) S =
        Module.finrank (adjoin K ({⟨jqModC K, ht⟩} : Set T)) T := by
    subst T
    rfl
  rw [congrDegree eq _ (jqModC_mem_full K M)]
  exact finrank_adjoin_jqModC_modularFunctionFieldFullC_eq_dedekindPsi K M
    (fun h => Nat.not_dvd_ordCompl (Fact.out : p.Prime) (NeZero.ne N)
      ((CharP.cast_eq_zero_iff K p M).mp h))

#print axioms finrank_fullC_eq_dedekindPsi_ordCompl

end ModularCurve
