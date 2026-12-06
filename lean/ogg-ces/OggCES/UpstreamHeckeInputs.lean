import OggCES.UpstreamHeckeFields
import OggCES.UpstreamPrincipalDivisors

/-! Integrality of the two actual Hecke field embeddings and principal divisors at every level. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular
set_option maxRecDepth 1500
set_option maxHeartbeats 700000
open ModularCurve AlgebraicCurve CompactWeil GlobalTate

variable (N r : ℕ) [NeZero N] [NeZero r]
local notation "hn" => NeZero.ne N
local notation "hr" => NeZero.ne r
local notation "hb" => Nat.mul_ne_zero hr hn
local notation "L₀" => field ℚ N hn
local notation "L₁" => field ℚ (r*N) hb
local instance (priority := 999999) rationalOperatorConstants (a : ℕ) (ha : a ≠ 0) :
    Algebra ℚ (field ℚ a ha) := (field ℚ a ha).toSubalgebra.algebra

private theorem isIntegral_transport {k E : Type*} [Field k] [Field E] [Algebra k E]
    {A A' B B' : IntermediateField k E} (ha : A = A') (hB : B = B')
    (f : A →ₐ[k] B) (g : A' →ₐ[k] B')
    (comm : ∀ x, (IntermediateField.equivOfEq hB) (f x) = g ((IntermediateField.equivOfEq ha) x)) :
    f.toRingHom.IsIntegral ↔ g.toRingHom.IsIntegral := by
  subst A' B'
  obtain rfl : f = g := AlgHom.ext comm
  rfl

theorem alphaIntegral : HeckeAlphaBarIntegral ℚ N r :=
  (isIntegral_transport (geometric_field ℚ N) (cmp_level (N := N) (r := r))
    _ _ (compare_alpha (N := N) (r := r))).mpr
    (RingHom.Finite.to_isIntegral (f := (actualAlpha (N := N) (r := r)).toRingHom)
      (Forgetful.finite_separable hn hb (dvd_mul_left N r)).1)

theorem betaIntegral : HeckeBetaBarIntegral ℚ N r :=
  (isIntegral_transport (geometric_field ℚ N) (cmp_level (N := N) (r := r))
    _ _ (compare_beta (N := N) (r := r))).mpr
    (RingHom.Finite.to_isIntegral (f := (actualBeta (N := N) (r := r)).toRingHom)
      (Degeneracy.finite_separable hn hb hr (dvd_refl _)).1)

theorem fullPrincipal (k : Type) [Field k] [CharZero k] (Q : ℕ) [NeZero Q] :
    HasPrincipalDivisors k (laurentBaseChange k (modularFunctionFieldFull Q)) := by
  have transfer {F : Type} [Field F] [Algebra k F] {A B : IntermediateField k F}
      (h : A = B) (target : HasPrincipalDivisors k B) : HasPrincipalDivisors k A := by
    subst B
    exact target
  exact transfer (geometric_field k Q) (hasPrincipalDivisors k (NeZero.ne Q))

end OggCES.J0.UpstreamModular
