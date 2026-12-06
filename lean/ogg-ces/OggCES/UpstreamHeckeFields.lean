import OggCES.UpstreamModularDegeneracy
import OggCES.UpstreamFLT.Def_ModularCurve_HeckeCorrespondence
import OggCES.CompactForgetfulNorm

/-! The two source degeneracy maps used in the Hecke correspondence under the
literal identifications of the level fields. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
open ModularCurve AlgebraicCurve GlobalTate

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {A A' B B' : IntermediateField k E}

def changeDivisors (h : A = A') : Divisor k A ≃+ Divisor k A' :=
  h ▸ AddEquiv.refl _

theorem change_correspondence (ha : A = A') (hb : B = B')
    (i j : A →ₐ[k] B) (i' j' : A' →ₐ[k] B') (hi : i.toRingHom.IsIntegral)
    (hj : j.toRingHom.IsIntegral) (hi' : i'.toRingHom.IsIntegral)
    (hj' : j'.toRingHom.IsIntegral)
    [HasPrincipalDivisors k B] [HasPrincipalDivisors k B']
    (left : ∀ x, (IntermediateField.equivOfEq hb) (i x) = i' ((IntermediateField.equivOfEq ha) x))
    (right : ∀ x, (IntermediateField.equivOfEq hb) (j x) = j' ((IntermediateField.equivOfEq ha) x))
    (d : Divisor k A) :
    changeDivisors ha (Divisor.correspondence i j hi hj d) =
      Divisor.correspondence i' j' hi' hj' (changeDivisors ha d) := by
  subst A' B'
  obtain rfl : i = i' := AlgHom.ext left
  obtain rfl : j = j' := AlgHom.ext right
  rfl

variable {N r : ℕ} [NeZero N] [NeZero r]
local instance (priority := 999999) alphaLevelAlgebra (a : ℕ) (ha : a ≠ 0) :
    Algebra ℚ (field ℚ a ha) := (field ℚ a ha).toSubalgebra.algebra

theorem cmp_level : laurentBaseChange ℚ (modularFunctionFieldFull (N * r)) =
    field ℚ (r * N) (Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne N)) := by
  rw [Nat.mul_comm N r]
  exact geometric_field ℚ (r*N)


def actualBeta : field ℚ N (NeZero.ne N) →ₐ[ℚ]
    field ℚ (r*N) (Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne N)) where
  toRingHom := Degeneracy.inclusion (NeZero.ne N) _ (NeZero.ne r) (dvd_refl _)
  commutes' c := DFunLike.congr_fun (Subsingleton.elim
    ((Degeneracy.inclusion (NeZero.ne N) _ (NeZero.ne r) (dvd_refl _)).comp (algebraMap ℚ _))
    (algebraMap ℚ (field ℚ (r*N) (Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne N))))) c

def actualAlpha : field ℚ N (NeZero.ne N) →ₐ[ℚ]
    field ℚ (r*N) (Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne N)) :=
  letI : Fact (N ∣ r*N) := ⟨dvd_mul_left _ _⟩
  CompactForgetful.fieldMap (M := N) (N := r*N) (NeZero.ne N) _

theorem compare_alpha (x : laurentBaseChange ℚ (modularFunctionFieldFull N)) :
    IntermediateField.equivOfEq (cmp_level (r := r) (N := N)) (heckeAlphaBar ℚ N r x) =
      actualAlpha (r := r) ((fieldEquiv ℚ N) x) := by
  apply Subtype.ext
  rfl

theorem compare_beta (x : laurentBaseChange ℚ (modularFunctionFieldFull N)) :
    IntermediateField.equivOfEq (cmp_level (r := r) (N := N)) (heckeBetaBar ℚ N r x) =
      actualBeta (r := r) ((fieldEquiv ℚ N) x) := by
  apply Subtype.ext
  exact (degeneracy_apply (r := r) (NeZero.ne N) _ (dvd_refl _) ((fieldEquiv ℚ N) x)).symm

end OggCES.J0.UpstreamModular
