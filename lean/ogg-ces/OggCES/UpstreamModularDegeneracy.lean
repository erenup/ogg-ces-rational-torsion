import OggCES.UpstreamModularFunctionField
import OggCES.UpstreamFLT.Def_ModularCurve_ArithmeticField
import OggCES.DegeneracyPullback
import OggCES.FourierGalois

/-! Coefficientwise Galois action and the degeneracy maps on the identified fields. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
open ModularCurve PowerSeries

variable (k : Type*) [Field k] [CharZero k]

def fieldEquiv (N : ℕ) [NeZero N] :
    laurentBaseChange k (modularFunctionFieldFull N) ≃ₐ[k] GlobalTate.field k N (NeZero.ne N) :=
  IntermediateField.equivOfEq (geometric_field k N)

private theorem equivOfEq_val {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A B : IntermediateField K L} (e : A = B) (x : A) : (IntermediateField.equivOfEq e x).val = x.val := rfl

private theorem fieldEquiv_val (N : ℕ) [NeZero N] (x : laurentBaseChange k (modularFunctionFieldFull N)) :
    (fieldEquiv k N x).val = x.val := equivOfEq_val (geometric_field k N) x

private theorem coeffMap_eq_act (σ : k ≃ₐ[ℚ] k) (z : LaurentSeries k) :
    coeffMap (σ : k →+* k) z = FourierGalois.act k σ.toRingEquiv z := rfl

theorem fieldEquiv_galois (N : ℕ) [NeZero N] (σ : k ≃ₐ[ℚ] k)
    (x : laurentBaseChange k (modularFunctionFieldFull N)) :
    (fieldEquiv k N (arithmeticRingAut (modularFunctionFieldFull N) σ x)).val =
      FourierGalois.act k σ.toRingEquiv (fieldEquiv k N x).val := by
  rw [fieldEquiv_val, fieldEquiv_val, coe_arithmeticRingAut_apply]
  exact coeffMap_eq_act k σ x.val

/-- Expanding the index in the Laurent field realizes arithmetic substitution on
every integral Fourier fraction. -/
theorem qExpand_asLaurent (d : ℕ) [NeZero d] (f : IntegralFourier.K) :
    qExpand k d (JFourier.asLaurent k f) =
      JFourier.asLaurent k (IntegralFourier.substitute d (NeZero.ne d) f) := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (PowerSeries ℤ) f
  simp only [map_div₀, IntegralFourier.substitute_series, JFourier.asLaurent,
    RingHom.comp_apply, IntegralFourier.specialize_series, IsFractionRing.lift_algebraMap,
    qExpand_ofPowerSeries, map_expand]

/-- Both degeneracy embeddings, including the dilated embedding, agree on all functions. -/
theorem degeneracy_apply {M N r : ℕ} (hm : M ≠ 0) (hn : N ≠ 0) [NeZero r] (h : r*M ∣ N)
    (x : GlobalTate.field ℚ M hm) :
    (Degeneracy.inclusion hm hn (NeZero.ne r) h x).val = qExpand ℚ r x.val := by
  obtain ⟨y,rfl⟩ := (Degeneracy.fourierEquiv hm).surjective x
  change (Degeneracy.inclusion hm hn (NeZero.ne r) h (FourierDivisor.function hm y)).val = _
  rw [Degeneracy.inclusion_function]
  exact (qExpand_asLaurent ℚ r y.val).symm

end OggCES.J0.UpstreamModular
