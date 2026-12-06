import OggCES.TensorChartPlaces
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Each rational closed point splits over an arbitrary characteristic-zero
constant field with total residue degree equal to its original degree. -/

section
noncomputable section
namespace OggCES.J0.TensorChartPlaces
open IsDedekindDomain
open scoped TensorProduct
variable (k A B : Type) [Field k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra ℚ A]
  [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra A B]
  (e : k ⊗[ℚ] A ≃ₐ[k] B) (h : inclusion k A B e = algebraMap A B) (v : HeightOneSpectrum A)

abbrev Above := {w : HeightOneSpectrum B // w.asIdeal.LiesOver v.asIdeal}

omit [IsDedekindDomain B] in
include h in
theorem mapped_ne_bot : v.asIdeal.map (algebraMap A B) ≠ ⊥ := by
  intro eq
  apply v.ne_bot
  exact le_bot_iff.mp (((Ideal.map_eq_bot_iff_le_ker _).mp eq).trans
    ((RingHom.injective_iff_ker_eq_bot _).mp (h ▸ inclusion_injective k A B e)).le)

include h in
theorem above_finite : Finite (Above A B v) := by
  have fin := Ideal.finite_factors (I := v.asIdeal.map (algebraMap A B)) (mapped_ne_bot k A B e h v)
  apply Set.Finite.to_subtype (s := {w : HeightOneSpectrum B | w.asIdeal.LiesOver v.asIdeal})
  apply fin.subset
  intro w hw
  exact Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (show w.asIdeal.LiesOver v.asIdeal from hw).over.le)

omit [IsDedekindDomain B] in
include h in
theorem mapped_eq_inf [Algebra.FiniteType ℚ A] :
    v.asIdeal.map (algebraMap A B) = ⨅ w : Above A B v, w.val.asIdeal := by
  let I := v.asIdeal
  let J := I.map (algebraMap A B)
  let : I.IsMaximal := v.isMaximal
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : FiniteDimensional ℚ (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℚ _
  let : Algebra.FormallyUnramified ℚ (A ⧸ I) := Algebra.FormallyUnramified.of_isSeparable _ _
  let : IsReduced (k ⊗[ℚ] (A ⧸ I)) := Algebra.FormallyUnramified.isReduced_of_field k _
  have red : J.IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    change IsReduced (B ⧸ I.map (algebraMap A B))
    rw [← h]
    exact isReduced_of_injective (fiber k A B e I).symm (fiber k A B e I).symm.injective
  apply le_antisymm
  · exact le_iInf fun w ↦ Ideal.map_le_iff_le_comap.mpr w.property.over.le
  · change _ ≤ J
    rw [← red.radical,Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le,hP⟩ ↦ ?_
    have hn : P ≠ ⊥ := fun eq ↦ mapped_ne_bot k A B e h v (le_bot_iff.mp (eq ▸ le))
    let w : HeightOneSpectrum B := ⟨P,hP,hn⟩
    have hv : P.LiesOver I := ⟨v.isMaximal.eq_of_le (hP.comap (algebraMap A B)).ne_top
      (Ideal.map_le_iff_le_comap.mp le)⟩
    exact iInf_le (fun z : Above A B v ↦ z.val.asIdeal) ⟨w,hv⟩

/-- The field fiber algebra decomposes into the product of the actual
residue fields at all the height-one primes above the given point. -/
def fiberResidueProduct [Algebra.FiniteType ℚ A] [Fintype (Above A B v)] :
    k ⊗[ℚ] (A ⧸ v.asIdeal) ≃ₐ[k] ((w : Above A B v) → B ⧸ w.val.asIdeal) := by
  let ps := fun w : Above A B v ↦ w.val.asIdeal
  have cop : Pairwise (Function.onFun IsCoprime ps) := fun x y hn ↦ by
    apply Ideal.isCoprime_of_isMaximal
    intro eq
    exact hn (Subtype.ext (HeightOneSpectrum.ext eq))
  let crt := Ideal.quotientInfRingEquivPiQuotient ps cop
  let iso : (B ⧸ ⨅ w, ps w) ≃ₐ[k] ((w : Above A B v) → B ⧸ ps w) :=
    { crt with commutes' := fun _ ↦ rfl }
  exact ((fiber k A B e v.asIdeal).trans (Ideal.quotientEquivAlgOfEq k (by
    rw [h,mapped_eq_inf k A B e h v]))).trans iso

include h in
theorem sum_residue_degrees [Algebra.FiniteType ℚ A] [Algebra.FiniteType k B]
    [Fintype (Above A B v)] :
    ∑ w : Above A B v, Module.finrank k (B ⧸ w.val.asIdeal) = Module.finrank ℚ (A ⧸ v.asIdeal) := by
  let (w : Above A B v) : Field (B ⧸ w.val.asIdeal) := Ideal.Quotient.field _
  let (w : Above A B v) : FiniteDimensional k (B ⧸ w.val.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  exact (Module.finrank_pi_fintype k).symm.trans
    ((fiberResidueProduct k A B e h v).toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange)

end OggCES.J0.TensorChartPlaces
