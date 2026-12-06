import OggCES.BadHeckeProduct

/-! The reverse push-pull describing U on the actual affine divisor group. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open IsDedekindDomain HeckeBranches
open scoped Polynomial

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable FractionRing.liftAlgebra

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))
local notation "Km" => GlobalTate.field ℚ N hn.ne'
local notation "Kn" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))
local notation "Rm" => GlobalTate.affineRing ℚ N hn.ne'
local notation "Rn" => GlobalTate.affineRing ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

def pushDivisor : (HeightOneSpectrum Rn →₀ ℤ) →+ (HeightOneSpectrum Rm →₀ ℤ) :=
  let alg : Algebra Rm Rn := (Degeneracy.affineInclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let : Module.Finite Rm Rn := Degeneracy.finite_extension hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
  NormPushforward.pushDivisor Rm Rn

def onDivisors : (HeightOneSpectrum Rm →₀ ℤ) →+ (HeightOneSpectrum Rm →₀ ℤ) :=
  (pushDivisor (r:=r) hn).comp (Forgetful.pullDivisor hn.ne' (hb).ne' (dvd_mul_left N r))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem push_principal (a : Kn) (na : a ≠ 0) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    letI : Module.Finite Km Kn := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).1
    NormPushforward.principal (R:=Rm) (Algebra.norm Km a) (Algebra.norm_ne_zero_iff.mpr na) =
      pushDivisor (r:=r) hn (NormPushforward.principal (R:=Rn) a na) := by
  let f := Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
  let := f.toAlgebra
  let alg : Algebra Rm Rn := (Degeneracy.affineInclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let _ : SMul Rm Rn := alg.toSMul
  let _ : Module Rm Rn := @Algebra.toModule Rm Rn _ _ alg
  let := (f.comp (algebraMap Rm Km)).toAlgebra
  let towerField : IsScalarTower Rm Km Kn := IsScalarTower.of_algebraMap_eq' rfl
  let towerRing : IsScalarTower Rm Rn Kn := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.IsTorsionFree Rm Rn := Module.isTorsionFree_iff_algebraMap_injective.mpr
    fun x y e ↦ Subtype.ext (f.injective (congrArg Subtype.val e))
  let : Module.Finite Rm Rn := Degeneracy.finite_extension hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
  let : Module.Finite Km Kn := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).1
  let : CharZero Rm := charZero_of_injective_ringHom (f := (algebraMap ℚ[X] Rm).comp Polynomial.C)
    (((algebraMap ℚ[X] Rm).comp Polynomial.C).injective)
  exact @NormPushforward.norm_principal_charZero Rm Rn _ _ _ _ _ _ _ Km Kn _ _ _ _ _ _ _ _
    towerField towerRing _ _ a na

theorem output_norm (u : IntegralFourier.Functions N) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    FourierDivisor.function hn.ne' (onFunctions (r:=r) hn u).toMul.val =
      Algebra.norm Km (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (FourierDivisor.function hn.ne' u.toMul.val)) := by
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  change (Degeneracy.fourierEquiv hn.ne') ((Degeneracy.fourierEquiv hn.ne').symm _) = _
  exact RingEquiv.apply_symm_apply _ _

theorem open_eq_principal {M : ℕ} (hm : M ≠ 0) (u : IntegralFourier.Functions M) :
    FourierDivisor.openDivisor hm u = NormPushforward.principal (R:=GlobalTate.affineRing ℚ M hm)
      (FourierDivisor.function hm u.toMul.val) ((map_ne_zero (Degeneracy.fourierEquiv hm)).mpr u.toMul.ne_zero) := by
  ext w
  rw [FourierDivisor.openDivisor_apply]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem norm_open (v : IntegralFourier.Functions (r*N)) (u : IntegralFourier.Functions N)
    (h : letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
         FourierDivisor.function hn.ne' u.toMul.val = Algebra.norm Km (FourierDivisor.function (hb).ne' v.toMul.val)) :
    FourierDivisor.openDivisor hn.ne' u = pushDivisor (r:=r) hn (FourierDivisor.openDivisor (hb).ne' v) := by
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let : Module.Finite Km Kn := (Degeneracy.finite_separable hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).1
  let a : Kn := FourierDivisor.function (hb).ne' v.toMul.val
  have na : a ≠ 0 := (map_ne_zero (Degeneracy.fourierEquiv (hb).ne')).mpr v.toMul.ne_zero
  have nu : FourierDivisor.function hn.ne' u.toMul.val ≠ 0 := (map_ne_zero (Degeneracy.fourierEquiv hn.ne')).mpr u.toMul.ne_zero
  have nx : Algebra.norm Km a ≠ 0 := fun e ↦ nu (h.trans e)
  exact (open_eq_principal hn.ne' u).trans
    ((NormPushforward.principal_congr (R:=Rm) (K:=Km) h nu nx).trans
      ((push_principal (r:=r) hn a na).trans (congrArg (pushDivisor (r:=r) hn) (open_eq_principal _ v).symm)))

theorem forgetful_value (u : IntegralFourier.Functions N) :
    Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (FourierDivisor.function hn.ne' u.toMul.val) =
      FourierDivisor.function (hb).ne' (Forgetful.pullFunctions (dvd_mul_left N r) u).toMul.val :=
  Forgetful.inclusion_function hn.ne' (hb).ne' (dvd_mul_left N r) u.toMul.val

set_option maxHeartbeats 1000000 in
theorem principal_correspondence (u : IntegralFourier.Functions N) :
    FourierDivisor.openDivisor hn.ne' (onFunctions (r:=r) hn u) =
      onDivisors (r:=r) hn (FourierDivisor.openDivisor hn.ne' u) := by
  let := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
  let v := Forgetful.pullFunctions (dvd_mul_left N r) u
  have h : FourierDivisor.function hn.ne' (onFunctions (r:=r) hn u).toMul.val = Algebra.norm Km (FourierDivisor.function (hb).ne' v.toMul.val) :=
    (output_norm (r:=r) hn u).trans (congrArg (Algebra.norm Km : Kn →* Km) (forgetful_value (r:=r) hn u))
  exact (norm_open (r:=r) hn v (onFunctions (r:=r) hn u) h).trans
    (congrArg (pushDivisor (r:=r) hn) (Forgetful.pull_principal hn.ne' (hb).ne' (dvd_mul_left N r) u))

end OggCES.J0.BadHecke
