import OggCES.CDTWeakGermEmbeddings
import OggCES.CDTAnalyticDegree
import OggCES.HeckeGermBranches
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Orbit size and the relative degree of bounded modular functions

The distinct translates of a tuple of bounded weak forms give distinct
embeddings of its field of definition into the meromorphic germs at i.
Thus the relative degree bounds the index of the common stabilizer.
-/

section
noncomputable section
namespace OggCES.CDT.WeakFields

open J0 CongruenceSubgroup UpperHalfPlane Filter Function ModularForm
open scoped MatrixGroups Topology Manifold
attribute [local instance 2000] rModule mModule
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

private theorem relative_rank_quotient {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (h : A ≤ B) [FiniteDimensional k B] :
    Module.finrank A (IntermediateField.extendScalars h) = Module.finrank k B / Module.finrank k A := by
  let _ : FiniteDimensional k A := intermediate_finite h
  have rank : Module.finrank k A * Module.finrank A (IntermediateField.extendScalars h) =
      Module.finrank k B := Module.finrank_mul_finrank k A (IntermediateField.extendScalars h)
  rw [← rank, Nat.mul_div_cancel_left _ (finite_field_rank_pos k A)]

variable {n : ℕ} (hn : 0 < n) {ι : Type*} (a : ι → BoundedForm (2*n))

include hn in
/-- Stabilizing every member of a family of forms has index at most the
relative field degree. The family need not be finite. -/
theorem orbit_index_le_relative_degree :
    (⨅ i, (stabilizer (a i).f).subgroupOf (Gamma (2*n))).index ≤
      Module.finrank base (R n) / Module.finrank base (M n) := by
  classical
  let z : ℍ := ⟨Complex.I, by simp⟩
  let := germAlgebra hn z
  let G := Gamma (2*n)
  let H : Subgroup G := ⨅ i, (stabilizer (a i).f).subgroupOf G
  let φ (q : G ⧸ H) := translatedEmbedding hn z q.out⁻¹
  have inject : Injective φ := by
    intro s t h
    have difference : s.out⁻¹ * t.out ∈ H := by
      apply Subgroup.mem_iInf.mpr
      intro i
      let b := a i
      have hb : b.value ∈ R n := by
        rw [R, if_neg hn.ne']
        exact IntermediateField.subset_adjoin _ _ b.value_generator
      let x : weakOverPrincipal n := ⟨b.value, hb⟩
      have eqn := congrArg (fun e : weakOverPrincipal n →ₐ[M n] DiscCenter.germs (z : ℂ) ↦ (e x).val) h
      change (translatedGerm hn z ((s.out)⁻¹ : G).val x).val = (translatedGerm hn z ((t.out)⁻¹ : G).val x).val at eqn
      rw [translatedGerm_apply hn z _ x b.realizes, translatedGerm_apply hn z _ x b.realizes] at eqn
      have holo (g : SL(2,ℤ)) : MDiff (fun w : ℍ ↦ b.f (g • w)) :=
        b.modular.1.comp (mdifferentiable_smul (g := g) (by
          change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ)
          simp))
      have same := HeckeBranches.analytic_unique z (holo ((s.out)⁻¹ : G).val) (holo ((t.out)⁻¹ : G).val) (Germ.coe_eq.mp eqn)
      intro w
      have ev := congrFun same (t.out.val • w)
      change b.f ((s.out.val⁻¹ * t.out.val) • w) = b.f w
      rw [mul_smul]
      exact ev.trans (congrArg b.f (inv_smul_smul t.out.val w))
    exact s.out_eq.symm.trans ((Quotient.sound (QuotientGroup.leftRel_apply.mpr difference)).trans t.out_eq)
  let := weak_relative_degree_bound.1 n
  let : FiniteDimensional (M n) (weakOverPrincipal n) :=
    finite_extend_of_le (principal_le_weak n) (le_refl (R n))
  let : Module.Free (M n) (weakOverPrincipal n) := Module.Free.of_divisionRing _ _
  have := Nat.card_le_card_of_injective _ inject
  have bound := this.trans (card_algHom_le_finrank (M n) (weakOverPrincipal n) (DiscCenter.germs (z : ℂ)))
  change H.index ≤ _
  exact bound.trans_eq (relative_rank_quotient (principal_le_weak n))

end OggCES.CDT.WeakFields
