import OggCES.GammaOneCuspSheets
import Theorems.Thm_AlgebraicCurve_exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed

/-! # Equality of normalized geometric pole multiplicities and parabolic widths -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup
open scoped MatrixGroups
variable (N : ℕ) [NeZero N]

theorem geometricCusps_finite : Finite (GeometricCusps N) :=
  let := cuspSheets_finite N
  Finite.of_surjective _ (cuspOfSheet_surjective N)

private theorem total_pole_multiplicity [Fintype (GeometricCusps N)] :
    (∑ v : GeometricCusps N, poleMultiplicity N v) = Nat.card (CuspSheets N) := by
  classical
  have trans : Transcendental (AlgebraicClosure ℚ) (geometricJ N) :=
    (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      (AlgebraicClosure ℚ) (Gamma1 N) (by rw [Gamma1_mem]; simp [T]) (geometricJ N) rfl).1
  obtain ⟨s,mem,deg⟩ := exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed
    (AlgebraicClosure ℚ) (geometricJ N) trans (finite_over_geometricJ N)
  let e : GeometricCusps N ≃ ↥s := Equiv.subtypeEquivRight fun v ↦ (mem v).symm
  have same : ∑ v : GeometricCusps N, (poleMultiplicity N v : ℤ) = ∑ v ∈ s, -v.ord (geometricJ N) := by
    rw [← Finset.sum_coe_sort s]
    apply Fintype.sum_equiv e
    exact fun v ↦ Int.toNat_of_nonneg (neg_nonneg.mpr v.property.le)
  have rank : Module.finrank (IntermediateField.adjoin (AlgebraicClosure ℚ)
      ({geometricJ N} : Set (x1FunctionFieldBar N))) (x1FunctionFieldBar N) = Nat.card (CuspSheets N) :=
    finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gamma1_eq_index
      (AlgebraicClosure ℚ) N (geometricJ N) rfl
  rw [deg,rank] at same
  exact_mod_cast same

private theorem total_sheet_fibres [Fintype (GeometricCusps N)] :
    (∑ v : GeometricCusps N, Nat.card {q : CuspSheets N // cuspOfSheet N q = v}) = Nat.card (CuspSheets N) := by
  classical
  let : Finite (CuspSheets N) := cuspSheets_finite N
  let : Fintype (CuspSheets N) := Fintype.ofFinite _
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (cuspOfSheet N))

/-- At every geometric cusp of every positive level, the j-map's pole
multiplicity equals the number of sheets in its parabolic orbit. -/
theorem poleMultiplicity_eq_sheetPeriod (q : CuspSheets N) :
    poleMultiplicity N (cuspOfSheet N q) = sheetPeriod N q := by
  classical
  let := geometricCusps_finite N
  let := Fintype.ofFinite (GeometricCusps N)
  let f := cuspOfSheet N
  let fibre (v : GeometricCusps N) := Nat.card {a : CuspSheets N // f a = v}
  have lower (a : CuspSheets N) : poleMultiplicity N (f a) ≤ sheetPeriod N a :=
    Nat.le_of_dvd (sheetPeriod_pos N a) (poleMultiplicity_dvd_sheetPeriod N a)
  have upper (v : GeometricCusps N) : poleMultiplicity N v ≤ fibre v := by
    obtain ⟨a,rfl⟩ := cuspOfSheet_surjective N v
    exact (lower a).trans (sheetPeriod_le_fibre N a)
  have equal : ∑ v : GeometricCusps N, poleMultiplicity N v = ∑ v : GeometricCusps N, fibre v :=
    (total_pole_multiplicity N).trans (total_sheet_fibres N).symm
  have right : fibre (f q) ≤ poleMultiplicity N (f q) := by
    by_contra! small
    exact (Finset.sum_lt_sum (fun v _ ↦ upper v) ⟨f q,Finset.mem_univ _,small⟩).ne equal
  exact (lower q).antisymm ((sheetPeriod_le_fibre N q).trans right)

/-- The normalized algebraic pole multiplicity divides k precisely when the
corresponding parabolic of exponent k returns to the projective congruence group. -/
theorem cuspPole_dvd_iff_parabolic (g : SL(2,ℤ)) (k : ℕ) :
    poleMultiplicity N ⟨fourierCuspPlace N g,fourierCuspPlace_pole N g⟩ ∣ k ↔
      g*T^k*g⁻¹ ∈ projectiveGammaOne N := by
  have e := poleMultiplicity_eq_sheetPeriod N (QuotientGroup.mk g⁻¹)
  change poleMultiplicity N ⟨fourierCuspPlace N g⁻¹⁻¹,_⟩ = _ at e
  simp only [inv_inv] at e
  rw [e,period_dvd_iff]

end OggCES.J1.Cuspidal

