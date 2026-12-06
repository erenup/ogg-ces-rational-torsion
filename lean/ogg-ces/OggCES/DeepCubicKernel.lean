import OggCES.RamifiedCubicKernel
import OggCES.CubicDilationLevel

/-! # Rational ternary kernel at levels divisible by nine -/

noncomputable section
namespace OggCES.J0.CubicCharacter
open CongruenceFourier IntegralFourier ModularGroup
open scoped MatrixGroups


private theorem deep_factor {N s m : ℕ} (pos : 0 < N) (sp : 0 < s) (ds : 3 ∣ s) (cop : ¬3 ∣ m)
    (fac : N = s*(3*m)) (lev : 3 ∣ N) (dc : s*3 ∣ N) {x : tower}
    (nx : x ≠ 0) (f : jField N) (fx : x^3 = fieldEmbedding N f) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*rationalEtaCube pos lev^i.val*dilatedEtaCube sp dc^k.val*h^3 := by
  have l : N = 3*(s*m) := fac.trans (by ac_rfl)
  apply factor_of_parabolic_values pos lev nx etaGenerator_ne_zero
    ((map_ne_zero _).mpr etaGenerator_ne_zero) fx (embedding_etaCube pos lev).symm
    (embedding_dilatedEtaCube sp dc).symm (etaGenerator_slash (translation 3)) (dilated_eta_upper sp)
    (by rw [l]; exact eta_lower_multiple (s*m)) (by rw [fac]; exact dilated_eta_lower sp m)
  exact parabolic_basis_deep ds cop

/-- Manuscript Lemma K9. The nonzero cubic root belongs to the full
arithmetic congruence tower and the factor h belongs to ℚ(X₀(N)). -/
theorem kernel_nine {N : ℕ} (pos : 0 < N) (nine : 9 ∣ N) (f : jField N) (nf : f ≠ 0)
    (root : ∃ x : tower, x^3 = fieldEmbedding N f) :
    ∃ (i k : ZMod 3) (c : ℚ) (h : jField N), c ≠ 0 ∧ h ≠ 0 ∧
      f = (c : jField N)*rationalEtaCube pos ((by decide : 3 ∣ 9).trans nine)^i.val*
        dilatedEtaCube (cubicDilation_pos N) (cubicDilation_level pos nine)^k.val*h^3 := by
  obtain ⟨x,fx⟩ := root
  have nx : x ≠ 0 := fun z ↦ (map_ne_zero (fieldEmbedding N)).mpr nf (fx.symm.trans (by simp [z]))
  obtain ⟨m,ds,cop,hm⟩ := level_decomposition pos nine
  exact deep_factor pos (cubicDilation_pos N) ds cop hm _ _ nx f fx

end OggCES.J0.CubicCharacter
