import Theorems.Thm_ModularCurve_exists_algEquiv_atkinLehner_fullC_of_prime_of_not_dvd
import Theorems.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.Thm_ModularCurve_ord_qInftyPlaceBar
import Definitions.Def_ModularCurve_QAdicPlaceMod

/-! # Four rational places of the level-fifteen modular function field -/

noncomputable section

namespace ModularCurve.Cuspidal
open AlgebraicCurve

private abbrev jAt (k : Type*) [Field k] (d : ℕ) [NeZero d] (hd : d ∣ 15) :
    modularFunctionFieldFullC k 15 :=
  ⟨qExpand k d (jqModC k), jqModCd_mem_full k 15 hd⟩

/-- The four rational cusps on the good level-fifteen fibre have distinct pole
orders of the classical j-function. -/
theorem four_rational_cusps_fifteen (k : Type*) [Field k] (h₃ : (3 : k) ≠ 0)
    (h₅ : (5 : k) ≠ 0) :
    ∃ e : Fin 4 ↪ {w : Place k (modularFunctionFieldFullC k 15) // w.deg = 1},
      ∀ i, (e i).1.ord ⟨jqModC k, jqModC_mem_full k 15⟩ = -((![1, 3, 5, 15] i : ℕ) : ℤ) := by
  classical
  let F := modularFunctionFieldFullC k 15
  have atInfty : ∃ j : F, (qSeriesBar k F j).order = -1 :=
    ⟨⟨jqModC k, jqModC_mem_full k 15⟩, order_jqModC_def k⟩
  let v := qInftyPlaceBar k F atInfty
  have pole (d : ℕ) [NeZero d] (hd : d ∣ 15) : v.ord (jAt k d hd) = -(d : ℤ) := by
    rw [ord_qInftyPlaceBar k atInfty]
    change (qExpand k d (jqModC k)).order = _
    rw [order_qExpandC k d (jqModC_ne_zero_def k), order_jqModC_def, mul_neg_one]
  let j := jAt k 1 (by decide)
  have move (d : ℕ) [NeZero d] (hd : d ∣ 15) (σ : F ≃ₐ[k] F)
      (h : σ j = jAt k d hd) :
      ∃ w : {w : Place k F // w.deg = 1}, w.val.ord j = -(d : ℤ) := by
    refine ⟨⟨σ.symm • v, (Place.deg_smul σ.symm v).trans (deg_qInftyPlaceBar k atInfty)⟩, ?_⟩
    have hw := Place.ord_smul σ.symm v (σ j)
    rw [AlgEquiv.symm_apply_apply] at hw
    exact hw.trans ((congrArg v.ord h).trans (pole d hd))
  obtain ⟨w₃, hw₃⟩ := exists_algEquiv_atkinLehner_fullC_of_prime_of_not_dvd k 5 3
    (by decide) (by decide) (by exact_mod_cast h₅) (by exact_mod_cast h₃)
  obtain ⟨w₅, hw₅⟩ := exists_algEquiv_atkinLehner_fullC_of_prime_of_not_dvd k 3 5
    (by decide) (by decide) (by exact_mod_cast h₃) (by exact_mod_cast h₅)
  have w3 : w₃ j = jAt k 3 (by decide) := (hw₃ 1 inferInstance (by decide)).1
  have w5 : w₅ j = jAt k 5 (by decide) := (hw₅ 1 inferInstance (by decide)).1
  have w15 : w₃ (jAt k 5 (by decide)) = jAt k 15 (by decide) :=
    (hw₃ 5 inferInstance (by decide)).1
  have individual (i : Fin 4) :
      ∃ w : {w : Place k F // w.deg = 1}, w.val.ord j = -((![1, 3, 5, 15] i : ℕ) : ℤ) := by
    fin_cases i
    · exact move 1 (by decide) (AlgEquiv.refl : F ≃ₐ[k] F) rfl
    · exact move 3 (by decide) w₃ w3
    · exact move 5 (by decide) w₅ w5
    · exact move 15 (by decide) (w₅.trans w₃) ((congrArg w₃ w5).trans w15)
  choose f hf using individual
  have inj : Function.Injective f := by
    intro i i' eq
    have sizes := (hf i).symm.trans ((congrArg (fun w => w.val.ord j) eq).trans (hf i'))
    have same : (![1, 3, 5, 15] i : ℕ) = ![1, 3, 5, 15] i' := by exact_mod_cast neg_inj.mp sizes
    exact (show Function.Injective (![1, 3, 5, 15] : Fin 4 → ℕ) by decide) same
  have equality : j = ⟨jqModC k, jqModC_mem_full k 15⟩ := Subtype.ext (qExpand_one_apply (jqModC k))
  exact ⟨⟨f, inj⟩, fun i => equality ▸ hf i⟩

end ModularCurve.Cuspidal
