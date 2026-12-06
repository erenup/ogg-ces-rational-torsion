import OggCES.UpstreamHeckeFields
import OggCES.FourierGalois

/-! The two Hecke embeddings and extension of the rational level fields by constants. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve GlobalTate FourierGalois
set_option maxHeartbeats 100000
attribute [local irreducible] JFourier.generatedField
local instance geometricAlgebra (k : Type) [Field k] [CharZero k] (n : ℕ) (h : n ≠ 0) :
    Algebra k (field k n h) := (field k n h).toSubalgebra.algebra
variable (k : Type) [Field k] [CharZero k] (N r : ℕ) [NeZero N] [NeZero r]
local notation "hN" => NeZero.ne N
local notation "hr" => NeZero.ne r
local notation "big" => Nat.mul_ne_zero hr hN

theorem geometric_level : laurentBaseChange k (modularFunctionFieldFull (N*r)) =
    field k (r*N) big := by
  rw [Nat.mul_comm N r]
  exact geometric_field k (r*N)

def geometricAlpha : field k N hN →ₐ[k] field k (r*N) big :=
  IntermediateField.inclusion (by
    rw [← geometric_field k N, ← geometric_level k N r]
    rw [laurentBaseChange, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact coeffEmb_mem_laurentBaseChange k ((full_degeneracy_le (dvd_mul_right N r)) hy))

theorem compare_geometricAlpha (x : laurentBaseChange k (modularFunctionFieldFull N)) :
    IntermediateField.equivOfEq (geometric_level k N r) (heckeAlphaBar k N r x) =
      geometricAlpha k N r (fieldEquiv k N x) := by
  apply Subtype.ext
  exact coe_heckeAlphaBar (L := k) N r x

def geometricBeta : field k N hN →ₐ[k] field k (r*N) big :=
  (IntermediateField.equivOfEq (geometric_level k N r)).toAlgHom.comp
    ((heckeBetaBar k N r).comp (fieldEquiv k N).symm.toAlgHom)

theorem geometricAlpha_coe (x : field k N hN) : (geometricAlpha k N r x).val = x.val := by
  exact IntermediateField.coe_inclusion _ _

private theorem transported_value {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A A' B B' : IntermediateField K L} (ha : A = A') (hb : B = B') (g : A →ₐ[K] B)
    (u : L → L) (val_g : ∀ x : A, (g x).val = u x.val) (x : A') :
    (((IntermediateField.equivOfEq hb).toAlgHom.comp
      (g.comp (IntermediateField.equivOfEq ha).symm.toAlgHom)) x).val = u x.val := by
  subst A' B'
  exact val_g x

theorem geometricBeta_coe (x : field k N hN) :
    (geometricBeta k N r x).val = qExpand k r x.val :=
  transported_value (geometric_field k N) (geometric_level k N r) (heckeBetaBar k N r)
    (qExpand k r) (coe_heckeBetaBar (L := k) N r) x

theorem coeffMap_qExpand {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) [NeZero n] (x : LaurentSeries R) :
    coeffMap f (qExpand R n x) = qExpand S n (coeffMap f x) := by
  ext j
  by_cases h : (n : ℤ) ∣ j
  · obtain ⟨m, rfl⟩ := h
    rw [coeffMap_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffMap_coeff]
  · rw [coeffMap_coeff, qExpand_coeff_of_not_dvd n _ h, map_zero, qExpand_coeff_of_not_dvd n _ h]

private theorem rationalInclusion_value (n : ℕ) (hn : n ≠ 0) (x : field ℚ n hn) :
    (rationalInclusion k n hn x).val = FourierBaseChange.coefficients k x.val := rfl

private theorem inclusion_subfield_value {A B : IntermediateField ℚ (LaurentSeries ℚ)}
    (h : A ≤ B) (x : A) :
    (Subfield.inclusion (S := A.toSubfield) (T := B.toSubfield) h x).val = x.val := rfl

private theorem forget_value {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m ∣ n)
    (x : field ℚ m hm) : (Forgetful.inclusion hm hn h x).val = x.val :=
  inclusion_subfield_value (Forgetful.field_le hm hn h) x

theorem geometricAlpha_rational (x : field ℚ N hN) :
    geometricAlpha k N r (rationalInclusion k N hN x) =
      rationalInclusion k (r*N) big (Forgetful.inclusion hN big (dvd_mul_left N r) x) := by
  apply Subtype.ext
  exact (geometricAlpha_coe k N r (rationalInclusion k N hN x)).trans
    ((rationalInclusion_value k N hN x).trans
      ((congrArg (FourierBaseChange.coefficients k)
        (forget_value hN big (dvd_mul_left N r) x).symm).trans
        (rationalInclusion_value k (r*N) big (Forgetful.inclusion hN big (dvd_mul_left N r) x)).symm))

theorem geometricBeta_rational (x : field ℚ N hN) :
    geometricBeta k N r (rationalInclusion k N hN x) =
      rationalInclusion k (r*N) big (Degeneracy.inclusion hN big hr (dvd_refl _) x) := by
  apply Subtype.ext
  rw [geometricBeta_coe, rationalInclusion_value, rationalInclusion_value, degeneracy_apply,
    ← coeffEmb_eq]
  exact (coeffMap_qExpand (algebraMap ℚ k) r x.val).symm

end OggCES.J0.UpstreamModular
