import OggCES.NormPushforward

/-! The push-pull correspondence on the actual rational affine normalizations,
and its action on the same Fourier functions used in the level induction. -/

section
noncomputable section

set_option maxHeartbeats 1200000

namespace OggCES.J0.AffineHecke

open IsDedekindDomain
open scoped Polynomial

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable FractionRing.liftAlgebra

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0) (h : M ∣ N)

local notation "Km" => GlobalTate.field ℚ M hm
local notation "Kn" => GlobalTate.field ℚ N hn
local notation "Rm" => GlobalTate.affineRing ℚ M hm
local notation "Rn" => GlobalTate.affineRing ℚ N hn

theorem torsionFree :
    letI alg : Algebra Rm Rn := (Forgetful.affineInclusion hm hn h).toRingHom.toAlgebra
    letI _ : SMul Rm Rn := alg.toSMul
    letI _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
    Module.IsTorsionFree Rm Rn := by
  let alg : Algebra Rm Rn := (Forgetful.affineInclusion hm hn h).toRingHom.toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr
    (fun x y e ↦ Subtype.ext ((Forgetful.inclusion hm hn h).injective (congrArg Subtype.val e)))

def pushDivisor : (HeightOneSpectrum Rn →₀ ℤ) →+ (HeightOneSpectrum Rm →₀ ℤ) :=
  let alg : Algebra Rm Rn := (Forgetful.affineInclusion hm hn h).toRingHom.toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let : Module.Finite Rm Rn := (Forgetful.finite_integral hm hn h).1
  NormPushforward.pushDivisor Rm Rn

def pushFunctions : IntegralFourier.Functions N →+ IntegralFourier.Functions M :=
  let := (Forgetful.inclusion hm hn h).toAlgebra
  (Units.map ((Degeneracy.fourierEquiv hm).symm.toMonoidHom.comp
    ((Algebra.norm Km).comp (Degeneracy.fourierEquiv hn).toMonoidHom))).toAdditive

theorem push_principal (u : IntegralFourier.Functions N) :
    FourierDivisor.openDivisor hm (pushFunctions hm hn h u) =
      pushDivisor hm hn h (FourierDivisor.openDivisor hn u) := by
  let := (Forgetful.inclusion hm hn h).toAlgebra
  let alg : Algebra Rm Rn := (Forgetful.affineInclusion hm hn h).toRingHom.toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let := ((Forgetful.inclusion hm hn h).comp (algebraMap Rm Km)).toAlgebra
  let towerField : IsScalarTower Rm Km Kn := IsScalarTower.of_algebraMap_eq' rfl
  let towerRing : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree Rm Rn := torsionFree hm hn h
  let : Module.Finite Rm Rn := (Forgetful.finite_integral hm hn h).1
  let : FiniteDimensional Km Kn := (Forgetful.finite_separable hm hn h).1
  let : CharZero Rm := charZero_of_injective_ringHom (f := (algebraMap ℚ[X] Rm).comp Polynomial.C)
    (((algebraMap ℚ[X] Rm).comp Polynomial.C).injective)
  let a := (Degeneracy.fourierEquiv hn) u.toMul.val
  have na : a ≠ 0 := (map_ne_zero _).mpr u.toMul.ne_zero
  have e := @NormPushforward.norm_principal_charZero Rm Rn _ _ _ _ _ _ _ Km Kn _ _ _ _ _ _ _ _
    towerField towerRing _ _ a na
  have eqn : FourierDivisor.function hm (pushFunctions hm hn h u).toMul.val = Algebra.norm Km a := by
    change (Degeneracy.fourierEquiv hm) ((Degeneracy.fourierEquiv hm).symm _) = _
    apply RingEquiv.apply_symm_apply
  calc
    _ = NormPushforward.principal (R := Rm) (Algebra.norm Km a) (Algebra.norm_ne_zero_iff.mpr na) := by
      ext w
      rw [FourierDivisor.openDivisor_apply,eqn]
      rfl
    _ = _ := e

section Correspondence

variable (N r : ℕ) (hn : N ≠ 0) (hr : r ≠ 0)

/-- The two projections of the level rN correspondence give an endomorphism
on rational open divisors. -/
def onDivisors : (HeightOneSpectrum (GlobalTate.affineRing ℚ N hn) →₀ ℤ) →+
    (HeightOneSpectrum (GlobalTate.affineRing ℚ N hn) →₀ ℤ) :=
  let big := Nat.mul_ne_zero hr hn
  (pushDivisor hn big (dvd_mul_left N r)).comp (Degeneracy.pullDivisor hn big hr (dvd_refl (r*N)))

/-- Pull back via q ↦ qʳ and take the function-field norm back along the
projection fixing q. -/
def onFunctions : IntegralFourier.Functions N →+ IntegralFourier.Functions N :=
  let big := Nat.mul_ne_zero hr hn
  (pushFunctions hn big (dvd_mul_left N r)).comp
    (Units.map (IntegralFourier.degeneracy hr (dvd_refl (r*N))).toMonoidHom).toAdditive

theorem principal_correspondence (u : IntegralFourier.Functions N) :
    FourierDivisor.openDivisor hn (onFunctions N r hn hr u) =
      onDivisors N r hn hr (FourierDivisor.openDivisor hn u) := by
  unfold onFunctions onDivisors
  rw [AddMonoidHom.comp_apply,push_principal,Degeneracy.pull_principal,AddMonoidHom.comp_apply]

end Correspondence
end OggCES.J0.AffineHecke
