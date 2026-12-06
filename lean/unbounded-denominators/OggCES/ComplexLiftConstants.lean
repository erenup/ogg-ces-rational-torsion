module

public import OggCES.TowerConstants
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! Extend an automorphism of the algebraic complex constants to the complex
field, then check independence of the extension on arithmetic Fourier series. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier

abbrev algebraicConstants := algebraicClosure ℚ ℂ

/-- Fix a transcendence basis, act on polynomial coefficients and extend to
the algebraic closure. No continuity of the resulting automorphism is used. -/
theorem exists_complex_lift (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, ∀ a : algebraicConstants, τ a = (σ a : ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis algebraicConstants ℂ
  let v := ((↑) : s → ℂ)
  let A := Algebra.adjoin algebraicConstants (Set.range v)
  let _ : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s algebraicConstants ≃ₐ[algebraicConstants] A := hs.1.aevalEquiv
  let act : A ≃+* A := (e.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s σ.toRingEquiv)).trans e.toRingEquiv
  let τ := IsAlgClosure.equivOfEquiv ℂ ℂ act
  refine ⟨τ.toRatAlgEquiv, fun a ↦ ?_⟩
  have inA : act (algebraMap algebraicConstants A a) = algebraMap algebraicConstants A (σ a) := by
    change e ((MvPolynomial.map σ.toRingHom) (e.symm (algebraMap algebraicConstants A a))) = _
    rw [e.symm.commutes]
    change e ((MvPolynomial.map σ.toRingHom) (MvPolynomial.C a)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes _
  change τ (algebraMap A ℂ (algebraMap algebraicConstants A a)) = _
  dsimp only [τ]
  rw [IsAlgClosure.equivOfEquiv_algebraMap, inA]
  rfl

def complexLift (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) : ℂ ≃ₐ[ℚ] ℂ :=
  (exists_complex_lift σ).choose

theorem complexLift_agrees (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (a : algebraicConstants) :
    complexLift σ a = (σ a : ℂ) := (exists_complex_lift σ).choose_spec a

theorem coefficient_action_independent {σ τ : ℂ ≃ₐ[ℚ] ℂ}
    (agree : ∀ a : algebraicConstants, σ a = τ a) (x : tower) :
    coefficientEquiv σ.toRingEquiv x.val = coefficientEquiv τ.toRingEquiv x.val := by
  ext q
  exact agree ⟨x.val.coeff q, mem_algebraicClosure_iff.mpr (tower_algebraic_coefficients x q)⟩

end OggCES.J0.CongruenceFourier
