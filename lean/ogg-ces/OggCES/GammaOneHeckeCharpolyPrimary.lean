import OggCES.IntegerPolynomialAction
import Theorems.Thm_CuspForm_finiteDimensional_Gamma1
import Theorems.Thm_ModularCurve_exists_map_eq_charpoly_heckeTLinOne_and_charpoly_tateHeckeRepOne_jOne_eq_map_sq
import Theorems.Thm_ModularCurve_JH_finite_and_free_and_finrank_tateModule_eq_two_mul_genusFF
import Theorems.Thm_ModularCurve_JH_exists_tateModule_proj_eq_of_mem_torsionBy
import Theorems.Thm_ModularCurve_heckeDiamondCommuteBar

/-! # The characteristic polynomial of the good Hecke operator on primary torsion -/

noncomputable section
namespace OggCES.J1.Cuspidal
open AlgebraicCurve ModularCurve Polynomial CongruenceSubgroup

private theorem tate_lifts (M p : ℕ) [NeZero M] [Fact p.Prime] :
    Module.Finite ℤ_[p] (TateModule p (JOne M)) ∧ Module.Free ℤ_[p] (TateModule p (JOne M)) ∧
    ∀ n : ℕ, ∀ z : JOne M, p^n • z = 0 →
      ∃ x : TateModule p (JOne M), TateModule.proj p (JOne M) n x = z := by
  let C := AlgebraicClosure ℚ
  let data (E : IntermediateField C (LaurentSeries C)) :=
    Module.Finite ℤ_[p] (TateModule p (Pic0 C E)) ∧ Module.Free ℤ_[p] (TateModule p (Pic0 C E)) ∧
      ∀ n : ℕ, ∀ z : Pic0 C E, p^n • z = 0 →
        ∃ x : TateModule p (Pic0 C E), TateModule.proj p (Pic0 C E) n x = z
  have eq : xHFunctionFieldBar M ⊥ = x1FunctionFieldBar M :=
    congrArg (laurentBaseChange C) (xHFunctionFieldC_bot ℚ M)
  change data (x1FunctionFieldBar M)
  rw [← eq]
  have rank := JH.finite_and_free_and_finrank_tateModule_eq_two_mul_genusFF M ⊥ p
  refine ⟨rank.1, rank.2.1, fun n z killed => ?_⟩
  apply JH.exists_tateModule_proj_eq_of_mem_torsionBy M ⊥ p n z
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  exact killed

/-- The integral characteristic polynomial Q of Tᵣ on weight-two cusp forms of
Γ₁(M) has Q²(Tᵣ) = 0 on every p-power torsion point of the geometric Jacobian.
The torsion prime may divide M. -/
theorem exists_cusp_hecke_charpoly_kills_primary (M p r : ℕ) [NeZero M] [Fact p.Prime]
    (prime : r.Prime) (good : ¬ r ∣ M) :
    letI := CuspForm.finiteDimensional_Gamma1 M 2
    ∃ Q : ℤ[X], Q.Monic ∧
      Q.map (algebraMap ℤ ℂ) = (CuspForm.heckeTLinOne 2 prime good).charpoly ∧
      ∀ n : ℕ, ∀ z : JOne M, p^n • z = 0 →
        aeval (heckeOperatorOneBar M ⟨r, prime⟩) (Q^2) • z = 0 := by
  let := CuspForm.finiteDimensional_Gamma1 M 2
  obtain ⟨finite, free, lifts⟩ := tate_lifts M p
  let := heckeModuleOneBar M
  let S := tateHeckeRepOne p (JOne M) (heckeGenOne ⟨r, prime⟩)
  let T := heckeOperatorOneBar M ⟨r, prime⟩
  obtain ⟨Q, monic, cusp, tate⟩ :=
    exists_map_eq_charpoly_heckeTLinOne_and_charpoly_tateHeckeRepOne_jOne_eq_map_sq M p prime good
  have ch : aeval S (Q^2) = 0 := by
    rw [← aeval_map_algebraMap ℤ_[p], ← tate]
    exact S.aeval_self_charpoly
  refine ⟨Q, monic, cusp, fun n z killed => ?_⟩
  obtain ⟨x, hx⟩ := lifts n z killed
  let π := TateModule.proj p (JOne M) n
  have comm (v : TateModule p (JOne M)) : π (S • v) = T • π v := by
    change heckeGenOne ⟨r, prime⟩ • (v : ℕ → JOne M) n = _
    exact heckeModuleOneBar_heckeGenOne_smul (heckeDiamondCommuteBar M) _ _
  have eq := map_aeval_smul_of_intertwines π S T comm (Q^2) x
  change aeval T (Q^2) • z = 0
  rw [← hx]
  exact eq.symm.trans (by rw [ch]; exact π.map_zero)

end OggCES.J1.Cuspidal
