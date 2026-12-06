import Mathlib.FieldTheory.KummerPolynomial

/-! # Change of generator in a Kummer algebra -/

noncomputable section
namespace OggCES.Kummer
open Polynomial
variable {K : Type*} [Field K]

/-- K[T]/(Tⁿ−a), with no irreducibility assumption. -/
abbrev powerAlgebra (n : ℕ) (a : K) := AdjoinRoot (X^n - C a)

/-- Multiplying the generator by h gives a map when the radicand is
multiplied by hⁿ. -/
def rescaleHom (n : ℕ) (a b h : K) (hab : a = h^n * b) :
    powerAlgebra n a →ₐ[K] powerAlgebra n b := by
  let z := AdjoinRoot.root (X^n - C b)
  let y := algebraMap K (powerAlgebra n b) h * z
  have hr : aeval y (X^n - C a) = 0 := by
    rw [aeval_sub, aeval_X_pow, aeval_C, sub_eq_zero]
    change (algebraMap K (powerAlgebra n b) h * z)^n = algebraMap K (powerAlgebra n b) a
    rw [mul_pow, show z^n = algebraMap K (powerAlgebra n b) b from root_X_pow_sub_C_pow n b,
      hab, map_mul, map_pow]
  exact AdjoinRoot.liftAlgHom _ (Algebra.ofId K _) y hr

theorem rescaleHom_root (n : ℕ) (a b h : K) (hab : a = h^n * b) :
    rescaleHom n a b h hab (AdjoinRoot.root (X^n-C a)) =
      algebraMap K (powerAlgebra n b) h * AdjoinRoot.root (X^n-C b) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- An nth-power change of radicand gives an isomorphism of the full
Kummer algebras, with the images of both distinguished roots specified. -/
theorem exists_rescale_equiv (n : ℕ) (a b : K) (h : Kˣ) (hab : a = h.val^n * b) :
    ∃ e : powerAlgebra n a ≃ₐ[K] powerAlgebra n b,
      e (AdjoinRoot.root (X^n-C a)) =
        algebraMap K (powerAlgebra n b) h.val * AdjoinRoot.root (X^n-C b) ∧
      e.symm (AdjoinRoot.root (X^n-C b)) =
        algebraMap K (powerAlgebra n a) (h⁻¹ : Kˣ).val * AdjoinRoot.root (X^n-C a) := by
  have hba : b = (h⁻¹ : Kˣ).val^n * a := by
    rw [hab, ← mul_assoc, ← mul_pow, h.inv_mul, one_pow, one_mul]
  let f := rescaleHom n a b h.val hab
  let g := rescaleHom n b a (h⁻¹ : Kˣ).val hba
  have hf := rescaleHom_root n a b h.val hab
  have hg := rescaleHom_root n b a (h⁻¹ : Kˣ).val hba
  have hfg : f.comp g = AlgHom.id K _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply, show g _ = _ from hg, map_mul,
      AlgHom.commutes, show f _ = _ from hf, ← mul_assoc, ← map_mul, h.inv_mul, map_one, one_mul]
  have hgf : g.comp f = AlgHom.id K _ := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply, show f _ = _ from hf, map_mul,
      AlgHom.commutes, show g _ = _ from hg, ← mul_assoc, ← map_mul, h.mul_inv, map_one, one_mul]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf,hf,hg⟩

end OggCES.Kummer

