import OggCES.GammaOneGoodReductionTorsion
import Theorems.Thm_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq
import Theorems.Thm_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull

/-! # The degree of the forgetful map from X₁(N) to X₀(N) -/

noncomputable section
namespace OggCES.J1.Forgetful

open ModularCurve AlgebraicCurve
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ

private theorem top_field : xHFunctionField N ⊤ = modularFunctionFieldFull N :=
  (xHFunctionFieldC_top ℚ N).trans (qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull N)

theorem field_inclusion : modularFunctionFieldFull N ≤ x1FunctionField N := by
  rw [← top_field]
  exact xHFunctionFieldC_le_x1 ℚ N ⊤

/-- The geometric pullback on Fourier functions preserves their Laurent expansions. -/
abbrev forgetfulMap : ↥(modularFunctionFieldBar N) →ₐ[C] ↥(x1FunctionFieldBar N) :=
  inclusionBar C (field_inclusion N)

/-- The geometric cover is finite. Its degree divides φ(N), as it is the
cardinality of the image of the diamond group acting on the geometric field. -/
theorem finite_and_degree_dvd : FiniteAlong C (forgetfulMap N) ∧ finrankAlong C (forgetfulMap N) ∣ N.totient := by
  classical
  let H : Subgroup (ZMod N)ˣ := ⊤
  obtain ⟨δ,_,fixed⟩ := exists_monoidHom_diamondAut_mem_xHFunctionField_iff N H
    (fun a ha ↦ ((heckeDiamondInputsAll N).2 a ha).1)
  have mem (x : x1FunctionField N) : (x : LaurentSeries ℚ) ∈ modularFunctionFieldFull N ↔ ∀ d : H, δ d x=x := by
    rw [← top_field]
    exact fixed x
  obtain ⟨_,finite,degree⟩ := laurentBaseChange_deck_galois_package C (field_inclusion N) δ
    (fun g x h ↦ (mem x).mp h g) (fun x h ↦ (mem x).mpr h)
  let action := (geomAut C (x1FunctionField N)).comp δ
  have size : Nat.card H = N.totient := by
    rw [show H=⊤ from rfl,Subgroup.card_top,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  exact ⟨finite,degree ▸ (size ▸ Subgroup.card_range_dvd action)⟩

theorem forgetful_integral : (forgetfulMap N).toRingHom.IsIntegral := by
  let := algebraAlong (forgetfulMap N)
  have : Module.Finite ↥(modularFunctionFieldBar N) ↥(x1FunctionFieldBar N) := (finite_and_degree_dvd N).1
  exact fun x ↦ Algebra.IsIntegral.isIntegral x

theorem forgetful_separable : SeparableAlong C (forgetfulMap N) := by
  let := algebraAlong (forgetfulMap N)
  have : Module.Finite ↥(modularFunctionFieldBar N) ↥(x1FunctionFieldBar N) := (finite_and_degree_dvd N).1
  exact inferInstanceAs (Algebra.IsSeparable ↥(modularFunctionFieldBar N) ↥(x1FunctionFieldBar N))

theorem forgetful_j : forgetfulMap N (CharPModel.jBar N) = Cuspidal.geometricJ N := by
  apply Subtype.ext
  exact map_jqModC (algebraMap ℚ C)

end OggCES.J1.Forgetful

