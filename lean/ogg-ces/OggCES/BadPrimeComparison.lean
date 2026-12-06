import OggCES.BadHeckeDivisor
import OggCES.FourierNormComparison
import OggCES.FourierCorrespondences

/-! Full bad-prime Fourier and divisor input for the genuine rational
Fourier fields and normalized affine curves. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open HeckeBranches Weierstrass LargePrime

variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [Fact r.Prime] (hn : 0 < N) [NeZero N] (bad : r ∣ N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))

private theorem inclusion_fourier {K : Type*} [Field K] {S T : Subfield K}
    (h : S ≤ T) (u : Additive Sˣ) :
    (Units.map T.subtype.toMonoidHom).toAdditive
        ((Units.map (Subfield.inclusion h).toMonoidHom).toAdditive u) =
      (Units.map S.subtype.toMonoidHom).toAdditive u := rfl

omit [Fact r.Prime] [NeZero N] in
private theorem lift_fourier_eq (u : IntegralFourier.Functions N) :
    ((IntegralFourier.padic p) (IntegralFourier.fourier (r*N)
      (Forgetful.pullFunctions (dvd_mul_left N r) u))).toMul =
    ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul :=
  congrArg (fun v ↦ (IntegralFourier.padic p v).toMul)
    (inclusion_fourier (IntegralFourier.jField_mono (dvd_mul_left N r)) u)

omit [NeZero N] in
private theorem norm_divisor_eq (u : IntegralFourier.Functions N) :
    FourierDivisor.openDivisor (hb).ne'
      ((Units.map (IntegralFourier.degeneracy (hp).ne_zero (dvd_refl (r*N))).toMonoidHom).toAdditive
        (onFunctions (r:=r) hn u)) =
      Degeneracy.pullDivisor hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))
        (onDivisors (r:=r) hn (FourierDivisor.openDivisor hn.ne' u)) := by
  rw [Degeneracy.pull_principal, principal_correspondence]

include bad in
private theorem norm_fourier_eq (hr : r.Prime) (u : IntegralFourier.Functions N) :
    ((IntegralFourier.padic p) (IntegralFourier.fourier (r*N)
      ((Units.map (IntegralFourier.degeneracy hr.ne_zero (dvd_refl (r*N))).toMonoidHom).toAdditive
        (onFunctions (r:=r) hn u)))).toMul =
      Units.map (expandFrac p r hr.ne_zero).toMonoidHom
        (normFrac r ((IntegralFourier.padic p) (IntegralFourier.fourier N u)).toMul) := by
  rw [← fourier_norm (p := p) hn bad u]
  apply Units.ext
  exact IntegralFourier.specialize_substitute p r hr.ne_zero _

include bad in
def affineComparison :
    BadPrimeFourier p r (FourierDivisor.openDivisor hn.ne') (FourierDivisor.openDivisor (hb).ne')
      ((IntegralFourier.padic p).comp (IntegralFourier.fourier N))
      ((IntegralFourier.padic p).comp (IntegralFourier.fourier (r*N))) where
  lift := Forgetful.pullFunctions (dvd_mul_left N r)
  norm := (Units.map (IntegralFourier.degeneracy (hp).ne_zero (dvd_refl (r*N))).toMonoidHom).toAdditive.comp
    (onFunctions (r:=r) hn)
  liftDiv := Forgetful.pullDivisor hn.ne' (hb).ne' (dvd_mul_left N r)
  normDiv := (Degeneracy.pullDivisor hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).comp (onDivisors (r:=r) hn)
  lift_divisor := Forgetful.pull_principal hn.ne' (hb).ne' (dvd_mul_left N r)
  norm_divisor := fun u ↦ norm_divisor_eq (N := N) (r := r) hn u
  lift_fourier := fun u ↦ lift_fourier_eq (N := N) (r := r) p u
  norm_fourier := fun hr u ↦ norm_fourier_eq (N := N) (r := r) p hn bad hr u

include bad in
/-- The target level is written N*r exactly as in LargePrime.LevelInputs. -/
def comparison :
    BadPrimeFourier p r (FourierDivisor.openDivisor hn.ne') (FourierDivisor.openDivisor (Nat.mul_pos hn (hp).pos).ne')
      ((IntegralFourier.padic p).comp (IntegralFourier.fourier N))
      ((IntegralFourier.padic p).comp (IntegralFourier.fourier (N*r))) := by
  have transport (M : ℕ) (e : r*N = M) (hm : M ≠ 0) :
      BadPrimeFourier p r (FourierDivisor.openDivisor hn.ne') (FourierDivisor.openDivisor hm)
        ((IntegralFourier.padic p).comp (IntegralFourier.fourier N))
        ((IntegralFourier.padic p).comp (IntegralFourier.fourier M)) := by
    subst M
    exact affineComparison p hn bad
  exact transport (N*r) (Nat.mul_comm r N) (Nat.mul_pos hn (hp).pos).ne'

end OggCES.J0.BadHecke
