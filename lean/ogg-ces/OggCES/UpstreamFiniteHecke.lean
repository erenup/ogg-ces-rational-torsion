import OggCES.FourierFiniteChange
import OggCES.UpstreamGeometricFieldLegs
import OggCES.UpstreamHeckeInputs
import OggCES.UpstreamFLT.FundamentalIdentity
import OggCES.UpstreamFLT.NormFormula
import OggCES.UpstreamFLT.Def_ModularCurve_HeckeTotal

/-!
# Finiteness and the Picard correspondence on the full level field

Both degeneracy maps come from finite separable extensions over the rationals.
Extending the coefficients preserves finiteness and gives the ramification identity
and principal-divisor norm formula required by the Hecke operator.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve FourierGalois GlobalTate ModularCurve

variable (k : Type) [Field k] [CharZero k] (N r : ℕ) [NeZero N] [NeZero r]
local notation "hn" => NeZero.ne N
local notation "hr" => NeZero.ne r
local notation "hb" => Nat.mul_ne_zero hr hn

theorem geometricAlpha_finite : (geometricAlpha k N r).toRingHom.Finite :=
  finite_constant_extension k hn hb _ _ (geometricAlpha_rational k N r)
    (Forgetful.finite_separable hn hb (dvd_mul_left N r)).1

theorem geometricBeta_finite : (geometricBeta k N r).toRingHom.Finite :=
  finite_constant_extension k hn hb _ _ (geometricBeta_rational k N r)
    (Degeneracy.finite_separable hn hb hr (dvd_refl _)).1

private theorem beta_transport (x : laurentBaseChange k (modularFunctionFieldFull N)) :
    IntermediateField.equivOfEq (geometric_level k N r) (heckeBetaBar k N r x) =
      geometricBeta k N r (fieldEquiv k N x) := by
  unfold geometricBeta
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]

private theorem finite_transport {K E : Type*} [Field K] [Field E] [Algebra K E]
    {A A' B B' : IntermediateField K E} (hA : A = A') (hB : B = B')
    (f : A →ₐ[K] B) (g : A' →ₐ[K] B')
    (comm : ∀ x, IntermediateField.equivOfEq hB (f x) =
      g (IntermediateField.equivOfEq hA x)) : f.toRingHom.Finite ↔ g.toRingHom.Finite := by
  subst A' B'
  obtain rfl : f = g := AlgHom.ext comm
  rfl

theorem heckeAlphaBar_finite : (heckeAlphaBar k N r).toRingHom.Finite :=
  (finite_transport (geometric_field k N) (geometric_level k N r)
    _ _ (compare_geometricAlpha k N r)).mpr (geometricAlpha_finite k N r)

theorem heckeBetaBar_finite : (heckeBetaBar k N r).toRingHom.Finite :=
  (finite_transport (geometric_field k N) (geometric_level k N r)
    _ _ (beta_transport k N r)).mpr (geometricBeta_finite k N r)

private theorem separable_along_of_finite {K E F : Type*} [Field K] [Field E] [Field F]
    [CharZero E] [Algebra K E] [Algebra K F] (f : E →ₐ[K] F) (hf : f.toRingHom.Finite) :
    SeparableAlong K f := by
  let := algebraAlong f
  have : FiniteDimensional E F := hf
  exact (inferInstance : Algebra.IsSeparable E F)

/-- All the inputs to the Picard correspondence hold at positive levels in characteristic zero. -/
theorem geometricHeckeInputs : HeckeInputsAlong k N r := by
  let := fullPrincipal k (N*r)
  have ha := heckeAlphaBar_finite k N r
  have hb' := heckeBetaBar_finite k N r
  exact heckeInputsAlong_intro ha.to_isIntegral hb'.to_isIntegral
    (fundamentalIdentityAlong _ hb'.to_isIntegral hb' (separable_along_of_finite _ hb'))
    ha (normFormulaAlong_of_separableAlong _ ha (separable_along_of_finite _ ha))

end OggCES.J0.UpstreamModular
