module
public import OggCES.SupportedGeometricQuotient

/-! The actual arithmetic Galois quotient on the geometric fixed field;
its invariant field consists precisely of the rational lower-level
Fourier functions contained in the finite field. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
open Function CongruenceSubgroup
open scoped MatrixGroups

variable (S : FiniteArithmeticSupport) {M : ℕ} (hm : 0 < M)

def restricted : (algebraicConstants ≃ₐ[ℚ] algebraicConstants) →* (S.E M ≃+* S.E M) where
  toFun σ :=
    { toFun x := ⟨_,S.E_stable M hm σ x.property⟩
      invFun x := ⟨_,S.E_stable M hm σ⁻¹ x.property⟩
      left_inv x := by
        apply Subtype.ext
        change (S.absolute σ⁻¹ * S.absolute σ) x.val = x.val
        rw [← map_mul,inv_mul_cancel,map_one]; rfl
      right_inv x := by
        apply Subtype.ext
        change (S.absolute σ * S.absolute σ⁻¹) x.val = x.val
        rw [← map_mul,mul_inv_cancel,map_one]; rfl
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_mul' x y := Subtype.ext (map_mul _ _ _) }
  map_one' := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_one S.absolute) x.val)
  map_mul' g h := RingEquiv.ext fun x ↦ Subtype.ext (RingEquiv.congr_fun (map_mul S.absolute g h) x.val)

theorem restricted_coe (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (x : S.E M) :
    (S.restricted hm σ x).val.val = orbitGalois σ x.val.val := rfl

theorem finite_arithmetic : Finite (S.restricted hm).range := by
  let _ := FiniteStableField.finite_image orbitGaloisAction S.arith S.finite
  let res (g : S.absolute.range) : (S.restricted hm).range := (S.restricted hm).rangeRestrict g.property.choose
  refine Finite.of_surjective res (fun t ↦ ?_)
  obtain ⟨σ,e⟩ := t.property
  let g := S.absolute.rangeRestrict σ
  refine ⟨g,Subtype.ext ?_⟩
  rw [← e]
  apply RingEquiv.ext
  intro x
  apply Subtype.ext
  exact RingEquiv.congr_fun g.property.choose_spec x.val

abbrev K := FixedPoints.subfield (S.restricted hm).range (S.E M)

abbrev arithmeticQuotient :=
  (MulSemiringAction.toAlgAut (S.restricted hm).range (S.K hm) (S.E M)).comp (S.restricted hm).rangeRestrict

theorem arithmetic_surjective : Surjective (S.arithmeticQuotient hm) := by
  let _ := S.finite_arithmetic hm
  exact (FixedPoints.toAlgAut_surjective (S.restricted hm).range _).comp (S.restricted hm).rangeRestrict_surjective

theorem arithmetic_galois : FiniteDimensional (S.K hm) (S.E M) ∧ IsGalois (S.K hm) (S.E M) := by
  let _ := S.finite_arithmetic hm
  exact ⟨inferInstance,inferInstance⟩

def lift (g : S.E M ≃ₐ[S.K hm] S.E M) := (S.arithmetic_surjective hm g).choose

theorem lift_spec (g : S.E M ≃ₐ[S.K hm] S.E M) : S.arithmeticQuotient hm (S.lift hm g) = g :=
  (S.arithmetic_surjective hm g).choose_spec

theorem lift_apply (g : S.E M ≃ₐ[S.K hm] S.E M) (v : S.E M) :
    orbitGalois (S.lift hm g) v.val.val = (g v).val.val :=
  congrArg (fun t : S.E M ↦ t.val.val) (AlgEquiv.congr_fun (S.lift_spec hm g) v)

theorem mem_K_iff (v : S.E M) : v ∈ S.K hm ↔
    ∃ a : IntegralFourier.jField M, (rationalFixedEmbedding M a).val = orbitIntoTower v.val.val := by
  rw [← gammaZero_rational_fixed hm, and_iff_right ((S.mem_E_iff M _).1 v.property)]
  constructor
  · intro h σ
    have e : S.restricted hm σ v = v := h ((S.restricted hm).rangeRestrict σ)
    exact congrArg (fun a : S.E M ↦ a.val.val.val) e
  · intro h u
    obtain ⟨σ,e⟩ := u.property
    change u.val v = v
    rw [← e]
    exact Subtype.ext (Subtype.ext (Subtype.ext (h σ)))

end OggCES.J0.CongruenceFourier.FiniteArithmeticSupport
