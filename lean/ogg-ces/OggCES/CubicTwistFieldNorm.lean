import OggCES.ParabolicFieldNorm
import OggCES.BadPrimeComparison
import OggCES.DeepCubicTowerPattern

/-! # The rational field norm and its Euler pattern when r divides the lower level -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier ParabolicNorm BadHecke
open PadicDisc FourierDivisor Weierstrass LargePrime

variable {M r : ℕ} [Fact r.Prime] (hm : 0 < M)
local notation "prime" => (Fact.out (p := r.Prime))
local notation "high" => (Nat.mul_pos (Nat.Prime.pos (Fact.out (p := r.Prime))) hm)

/-- The product formula for an arbitrary rational function in the upper field. -/
theorem parabolic_norm_product (bad : r ∣ M) (f : Functions (r*M)) :
    fieldEmbedding M (fieldNorm hm prime f).toMul.val =
      ∏ j : ZMod r, modularSlash (translated j) (towerDivide (prime).pos (fieldEmbedding (r*M) f.toMul.val)) := by
  let A := GlobalTate.field ℚ M hm.ne'
  let B := GlobalTate.field ℚ (r*M) (high).ne'
  let := (Degeneracy.inclusion hm.ne' (high).ne' (prime).ne_zero (dvd_refl (r*M))).toAlgebra
  let : FiniteDimensional A B := (Degeneracy.finite_separable hm.ne' (high).ne' (prime).ne_zero (dvd_refl (r*M))).1
  let : Algebra.IsSeparable A B := (Degeneracy.finite_separable hm.ne' (high).ne' (prime).ne_zero (dvd_refl (r*M))).2
  let x := Degeneracy.fourierEquiv (high).ne' f.toMul.val
  have size : Fintype.card (ZMod r) = Module.finrank A B := by
    exact (show Fintype.card (ZMod r) = indexAt M r by simp [indexAt, bad]).trans (degree_dilation hm prime).symm
  have prod := HeckeBranches.norm_product (K := A) (L := B) (embed hm)
    (fun j : ZMod r ↦ branch hm (prime).pos (translated j)) (fun j ↦ branch_restrict hm (prime).pos (translated_mem M j))
    (translated_injective hm (prime).pos) size x
  calc
    _ = embed hm (Algebra.norm A x) := rfl
    _ = _ := prod.trans (Finset.prod_congr rfl fun j _ ↦ by
      change modularSlash (translated j) (towerDivide (prime).pos (fieldEmbedding _
        ((Degeneracy.fourierEquiv _).symm ((Degeneracy.fourierEquiv _) f.toMul.val)))) = _
      rw [RingEquiv.symm_apply_apply])

private theorem onFunctions_is_norm (f : Functions M) :
    onFunctions (r := r) hm f = fieldNorm hm prime (Forgetful.pullFunctions (dvd_mul_left M r) f) := by
  let := (Degeneracy.inclusion hm.ne' (high).ne' (prime).ne_zero (dvd_refl (r*M))).toAlgebra
  apply Additive.toMul.injective
  apply Units.ext
  apply (Degeneracy.fourierEquiv hm.ne').injective
  change FourierDivisor.function hm.ne' (onFunctions hm f).toMul.val =
    Degeneracy.fourierEquiv hm.ne' ((Degeneracy.fourierEquiv hm.ne').symm _)
  rw [RingEquiv.apply_symm_apply, output_norm (r := r) hm f, forgetful_value (r := r) hm f]
  rfl

private theorem inclusion_value {K : Type*} [Field K] {S T : Subfield K} (d : S ≤ T) (f : Additive Sˣ) :
    ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive f).toMul.val.val = f.toMul.val.val := rfl

private theorem inclusion_fourier {K : Type*} [Field K] {S T : Subfield K} (d : S ≤ T) (f : Additive Sˣ) :
    (Units.map T.subtype.toMonoidHom).toAdditive ((Units.map (Subfield.inclusion d).toMonoidHom).toAdditive f) =
      (Units.map S.subtype.toMonoidHom).toAdditive f := rfl

private theorem forgetful_embedding {L N : ℕ} (d : L ∣ N) (f : Functions L) :
    fieldEmbedding N (Forgetful.pullFunctions d f).toMul.val = fieldEmbedding L f.toMul.val := by
  apply Subtype.ext
  change ((rationalFixedEmbedding N _).val).val = ((rationalFixedEmbedding L _).val).val
  rw [rationalFixedEmbedding_val, rationalFixedEmbedding_val]
  exact congrArg (fun x : IntegralFourier.K ↦ laurentAt one_pos (JFourier.asLaurent ℂ x)) (inclusion_value (jField_mono d) f)

set_option maxHeartbeats 1200000 in
/-- On level rM the usual U_r norm of f agrees with the pullback of its norm to M.
Both norms have the very same r branches after embedding in the full tower. -/
theorem onFunctions_eq_pull_norm (bad : r ∣ M) (f : Functions (r*M)) :
    onFunctions (r := r) high f = Forgetful.pullFunctions (dvd_mul_left M r) (fieldNorm hm prime f) := by
  have upper : r ∣ r*M := dvd_mul_right _ _
  rw [onFunctions_is_norm high f]
  apply Additive.toMul.injective
  apply Units.ext
  apply (fieldEmbedding (r*M)).injective
  rw [forgetful_embedding, parabolic_norm_product high upper, parabolic_norm_product hm bad, forgetful_embedding]

private theorem forgetful_fourier {L N : ℕ} (d : L ∣ N) (f : Functions L) :
    fourier N (Forgetful.pullFunctions d f) = fourier L f := inclusion_fourier (jField_mono d) f

/-- The Euler pattern of the field norm is U_r applied to the original pattern. -/
theorem fieldNorm_pattern (p : ℕ) [Fact p.Prime] (bad : r ∣ M) (f : Functions (r*M)) :
    rationalFourierPattern p M (fieldNorm hm prime f) = patternU r (rationalFourierPattern p (r*M) f) := by
  let _ : NeZero (r*M) := ⟨(high).ne'⟩
  have e := fourier_norm (p := p) high (dvd_mul_right r M) f
  rw [onFunctions_eq_pull_norm hm bad, forgetful_fourier] at e
  exact (congrArg (fun z ↦ Weierstrass.pattern p (Additive.ofMul z)) e).trans (pattern_normFrac r prime _)

end OggCES.J0.CubicDescent

