module

public import OggCES.AlgebraicTensorNormal
public import OggCES.PureTensorNormal
public import OggCES.PlaneNormalization

/-! The scheme-theoretic change of constants of the normalized affine Fourier
curve. The result applies to every characteristic-zero extension of ℚ. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.NormalBaseChange

open scoped TensorProduct

private theorem algebraicStep (k A S L : Type*) [Field k] [CommRing A] [Algebra k A]
    [Field S] [CharZero S] [Field L] [Algebra k S] [Algebra S L] :
    AlgebraicStep k A S L := by
  intro alg dom normal total
  exact algebraic_tensor_normal S (S ⊗[k] A) L

/-- An integral tensor product with a field extension in characteristic zero
preserves integral closedness. -/
theorem tensor_normal (k A L : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [IsDomain A] [IsIntegrallyClosed A] [Field L] [Algebra k L] [IsDomain (A ⊗[k] L)] :
    IsIntegrallyClosed (A ⊗[k] L) := by
  apply tensor_normal_of_algebraic k A L
  intro S
  let : CharZero S := charZero_of_injective_ringHom (f := algebraMap k S) (algebraMap k S).injective
  exact algebraicStep k A S L

end OggCES.J0.NormalBaseChange

namespace OggCES.J0.NormalizedScalarChange

open PlaneNormalization
open scoped TensorProduct
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

/-- The canonical coefficient map from the scalar extension of the rational
normalization to the normalization over the new constants is bijective. -/
theorem tensor_bijective : Function.Bijective (tensorInclusion L N hN) := by
  let A := regular ℚ N hN
  let e := (Algebra.TensorProduct.comm ℚ A L).toRingEquiv
  let := tensor_isDomain L N hN
  let : IsDomain (A ⊗[ℚ] L) := Function.Injective.isDomain e e.injective
  let : IsIntegrallyClosed A := inferInstanceAs (IsIntegrallyClosed (GlobalTate.affineRing ℚ N hN))
  let := NormalBaseChange.tensor_normal ℚ A L
  let : IsIntegrallyClosed (L ⊗[ℚ] A) := IsIntegrallyClosed.of_equiv (R := A ⊗[ℚ] L) e
  exact ⟨tensorInclusion_injective L N hN, surjective_of_integrallyClosed L N hN⟩

def normalizationEquiv :
    L ⊗[ℚ] (regular ℚ N hN) ≃ₐ[L] regular L N hN :=
  AlgEquiv.ofBijective _ (tensor_bijective L N hN)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The spectrum of the affine normalization over L is the actual fiber
product of the rational affine normalization with Spec L over Spec ℚ. -/
def affineBaseChange (k : Type) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (regular ℚ N hN)))) ≅
      Spec (.of (regular k N hN)) :=
  AlgebraicGeometry.pullbackSpecIso ℚ k (regular ℚ N hN) ≪≫
    Scheme.Spec.mapIso (normalizationEquiv k N hN).symm.toRingEquiv.toCommRingCatIso.op

open IsDedekindDomain

/-- The prime on the base-changed rational normalization cut out by positive
Tate-germ order at β. Its elements are actual tensors of regular functions. -/
theorem unique_tensor_center (p : ℕ) [Fact p.Prime] (W : Type*) [NontriviallyNormedField W]
    [CompleteSpace W] [NormedAlgebra ℚ_[p] W] [CharZero W] (N : ℕ) (hN : N ≠ 0)
    (β : W) (ne : β ≠ 0) (hb : ‖β‖ < 1) :
    ∃! w : HeightOneSpectrum (W ⊗[ℚ] (regular ℚ N hN)), ∀ t,
      t ∈ w.asIdeal ↔ DiscCenter.germValuation β (LevelBaseChange.realization p W N hN β hb
        (tensorInclusion W N hN t).val) < 1 := by
  obtain ⟨v, hv, _⟩ := GlobalTate.unique_center p W N hN β ne hb
  let w := HeightOneSpectrum.comap (tensorInclusion W N hN).toRingHom (tensor_bijective W N hN).2 v
  have mem (t : W ⊗[ℚ] (regular ℚ N hN)) : t ∈ w.asIdeal ↔
      DiscCenter.germValuation β (LevelBaseChange.realization p W N hN β hb (tensorInclusion W N hN t).val) < 1 := by
    let r := tensorInclusion W N hN t
    have eqn := DFunLike.congr_fun hv r.val
    change DiscCenter.germValuation β (LevelBaseChange.realization p W N hN β hb r.val) =
      v.valuation (GlobalTate.field W N hN) r.val at eqn
    rw [eqn]
    exact (v.valuation_lt_one_iff_mem (K := GlobalTate.field W N hN) r).symm
  exact ⟨w, mem, fun y hy ↦ HeightOneSpectrum.ext (Ideal.ext fun t ↦ (hy t).trans (mem t).symm)⟩

end OggCES.J0.NormalizedScalarChange
