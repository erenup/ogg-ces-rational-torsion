module

public import OggCES.GlobalConjugateBranch
public import OggCES.ArchGlobalExpansion

/-! Every conjugate of a weight-zero algebraic Fourier expansion is
realized by a finite-index weak modular function at the original width. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.ArchConvergence

open UpperHalfPlane TraceCongruence
open scoped MatrixGroups

theorem weightZero_conjugate {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (ι σ : K →ₐ[ℚ] ℂ) {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → K) (he : Expansion h (ι ∘ a) f) :
    ∃ (F : ℍ → ℂ) (Δ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ),
      Δ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F ∈ weakForms Δ 0 v ∧ Expansion h (σ ∘ a) F := by
  obtain ⟨r,hr,an,sum,z,F,Δ,v,inside,fin,hv,weak,matchGerm⟩ := global_conjugate_germ ι σ hw hf hh a he
  exact ⟨F,Δ,v,fin,hv,weak,expansion_of_germ hh (σ ∘ a) weak.1 hr an sum z inside matchGerm⟩

end OggCES.J0.ArchConvergence

