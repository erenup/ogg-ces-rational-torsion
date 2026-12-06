import OggCES.HeckeBranchEnumeration
import OggCES.ModularEquationDegree
import Mathlib.RingTheory.Norm.Transitivity

/-! The actual arithmetic norm is the product over the good-prime double
cosets, in complex meromorphic germs. -/

section
noncomputable section

namespace OggCES.J0.HeckeBranches

open Function UpperHalfPlane
open scoped MatrixGroups

theorem norm_product {K L E I : Type*} [Field K] [Field L] [Field E] [Fintype I]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (base : K →+* E) (f : I → L →+* E) (fix : ∀ i, (f i).comp (algebraMap K L) = base)
    (distinct : Injective f) (size : Fintype.card I = Module.finrank K L) (x : L) :
    base (Algebra.norm K x) = ∏ i, f i x := by
  classical
  let T := AlgebraicClosure E
  let := base.toAlgebra
  let := ((algebraMap E T).comp base).toAlgebra
  let e (i : I) : L →ₐ[K] T :=
    { (algebraMap E T).comp (f i) with commutes' := fun c ↦ congrArg (algebraMap E T) (RingHom.congr_fun (fix i) c) }
  have inj : Injective e := by
    intro i j eq
    apply distinct
    apply RingHom.ext
    intro y
    exact (algebraMap E T).injective (DFunLike.congr_fun eq y)
  have size' : Fintype.card I = Fintype.card (L →ₐ[K] T) := by rwa [AlgHom.card]
  let equiv := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj,size'⟩)
  apply (algebraMap E T).injective
  rw [map_prod]
  change algebraMap K T (Algebra.norm K x) = ∏ i, e i x
  rw [Algebra.norm_eq_prod_embeddings]
  exact (equiv.prod_comp (fun σ ↦ σ x)).symm

variable {N r : ℕ} [NeZero N] [Fact r.Prime] (hn : 0 < N) (cop : r.Coprime N) (z : ℍ)

local notation "hb" => (level_pos r hn)
local notation "dvd" => (dvd_mul_left N r)
local notation "K" => GlobalTate.field ℚ N hn.ne'
local notation "L" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

set_option maxHeartbeats 2400000 in
/-- The pointwise equality of meromorphic germs uses all r+1 embeddings
of the rational function field at the higher level. -/
theorem forgetful_norm (x : L) :
    letI := (Forgetful.inclusion hn.ne' (hb).ne' dvd).toAlgebra
    rational hn z 1 (Algebra.norm K x) = ∏ s : Option (ZMod r), branch hn z cop s x := by
  let := (Forgetful.inclusion hn.ne' (hb).ne' dvd).toAlgebra
  let : FiniteDimensional K L := (Forgetful.finite_separable hn.ne' (hb).ne' dvd).1
  let : Algebra.IsSeparable K L := (Forgetful.finite_separable hn.ne' (hb).ne' dvd).2
  apply norm_product _ _ (fun s ↦ restrict_branch hn z (GoodHecke.representative cop s))
    (branch_injective hn z cop)
  rw [Fintype.card_option,ZMod.card,ModularEquation.relative_field_degree hn cop]

/-- The Hecke operator on the original arithmetic Fourier functions has
precisely the double-coset product of the pullback as its meromorphic germ. -/
theorem hecke_product (u : IntegralFourier.Functions N) :
    rational hn z 1 (FourierDivisor.function hn.ne'
      (AffineHecke.onFunctions N r hn.ne' (Fact.out : r.Prime).ne_zero u).toMul.val) =
      ∏ s : Option (ZMod r), branch hn z cop s
        (Degeneracy.inclusion hn.ne' (hb).ne' (Fact.out : r.Prime).ne_zero (dvd_refl (r*N))
          (FourierDivisor.function hn.ne' u.toMul.val)) := by
  let := (Forgetful.inclusion hn.ne' (hb).ne' dvd).toAlgebra
  rw [Degeneracy.inclusion_function]
  rw [← forgetful_norm hn cop z]
  congr 1
  change (Degeneracy.fourierEquiv hn.ne') ((Degeneracy.fourierEquiv hn.ne').symm _) = _
  exact RingEquiv.apply_symm_apply _ _

end OggCES.J0.HeckeBranches
