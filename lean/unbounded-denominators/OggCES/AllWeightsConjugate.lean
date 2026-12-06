module
public import OggCES.WeightZeroConjugates
public import OggCES.EtaWeightDescent

/-! Conjugate realizations of weak modular forms over algebraic extensions
of the rationals, in every integral weight and at the original Fourier width. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.ArchConvergence
open UpperHalfPlane TraceCongruence EtaWeight NumberField
open scoped MatrixGroups NumberField

theorem all_weights_conjugate {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (ι σ : K →ₐ[ℚ] ℂ) {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {k : ℤ} {w : SL(2,ℤ) → ℕ}
    (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ k w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → K) (he : Expansion h (ι ∘ a) f) :
    ∃ (F : ℍ → ℂ) (Δ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ),
      Δ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F ∈ weakForms Δ k v ∧ Expansion h (σ ∘ a) F := by
  apply from_weight_zero ι.toRingHom σ.toRingHom hh _ k a ⟨f,Γ,w,inferInstance,hw,hf,he⟩
  rintro b ⟨F,H,v,hH,hv,hvF,e⟩
  exact weightZero_conjugate ι σ hv hvF hh b e

/-- The number-field form of CDT follows from the integer-coefficient
theorem, without any hypothesis about realizations of conjugates. -/
theorem numberFieldCDT_of_integerCDT {K : Type*} [Field K] [NumberField K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ) : CongruenceFourier.NumberFieldCDT ι := by
  apply numberFieldCDT_of_embeddings cdt ι
  intro Γ fi k w hw f hf h hh a he σ
  exact all_weights_conjugate ι σ hw hf hh (fun n ↦ (a n : K)) he

end OggCES.J0.ArchConvergence
