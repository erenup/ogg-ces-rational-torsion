import OggCES.CubicUpperTranslation
import OggCES.CubicTrivialCharacters
import OggCES.DeepCubicTowerPattern

/-! # The K9 factorization with zero Euler pattern and trivial translation character -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier TernaryUnits PadicDisc

theorem character_unique {M : ℕ} {x : tower} (nx : x ≠ 0) {χ ψ : descentSubgroup M 3 →* MuThree}
    (hχ : IsTranslationCharacter M x χ) (hψ : IsTranslationCharacter M x ψ) : χ = ψ := by
  obtain ⟨y,hy,ly⟩ := hχ
  obtain ⟨w,hw,lw⟩ := hψ
  exact multiplier_unique (root_ne nx hy) ly (multiplier_congr_cube (root_ne nx hw) (hy.trans hw.symm) lw)

theorem character_natpow {M : ℕ} {x : tower} {χ : descentSubgroup M 3 →* MuThree}
    (hχ : IsTranslationCharacter M x χ) (n : ℕ) : IsTranslationCharacter M (x^n) (χ^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact character_of_period_one M one_ne_zero (map_one _)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact character_product ih hχ

theorem upperDifference_pow_eq_one {M : ℕ} (mp : 0<M) (three : 3 ∣ M) {i : ZMod 3}
    (eqn : upperDifference three^i.val = 1) : i=0 := by
  obtain ⟨k,hk⟩ := upperDifference_detected mp three
  have h := DFunLike.congr_fun eqn k
  change upperDifference three k^i.val = 1 at h
  have e := congrArg CubicCharacter.exponent h
  change (exponentRoot.symm ((upperDifference three k)^i.val)).toAdd = (exponentRoot.symm 1).toAdd at e
  rw [map_pow,toAdd_pow,map_one,toAdd_one,nsmul_eq_mul,ZMod.natCast_zmod_val] at e
  change i * exponent (upperDifference three k)=0 at e
  simpa only [hk,mul_one] using e

/-- The factor u_b disappears from K9 if both the pattern and c_T
vanish. The second eta factor and the cube are rational at level 3M. -/
theorem zero_pattern_trivial_kernel {M : ℕ} (mp : 0<M) (three : 3 ∣ M) (f : Functions (3*M))
    (allowed : LargePrime.Allowed (FourierDivisor.openDivisor (Nat.mul_pos (by decide : 0<3) mp).ne') 3 f)
    (zero : rationalFourierPattern 3 (3*M) f = 0)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val 1) :
    let np := Nat.mul_pos (by decide : 0<3) mp
    let nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
    ∃ (k : ZMod 3) (c : ℚ) (h : jField (3*M)), c ≠ 0 ∧ h ≠ 0 ∧
      f.toMul.val=(c : jField (3*M))*dilatedEtaCube (cubicDilation_pos (3*M)) (cubicDilation_level np nine)^k.val*h^3 := by
  let rp : 0<3 := by decide
  let np := Nat.mul_pos rp mp
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  let E := (towerDivide rp).comp (fieldEmbedding (3*M))
  obtain ⟨i,k,c,h,nc,nh,fac⟩ := kernel_nine np nine f.toMul.val f.toMul.ne_zero ((tower_cube_iff_zero np f allowed).mpr zero)
  obtain ⟨_,ds,_,_⟩ := level_decomposition np nine
  have cc : IsTranslationCharacter M (E (c:jField (3*M))) 1 := by
    simpa only [map_ratCast] using character_rational_dilation (M:=M) (c:jField M) (by exact_mod_cast nc)
  have ub : IsTranslationCharacter M (E (rationalEtaCube np (dvd_mul_right 3 M))) (upperDifference three) :=
    character_eta mp three
  have uc : IsTranslationCharacter M (E (dilatedEtaCube (cubicDilation_pos (3*M)) (cubicDilation_level np nine))) 1 :=
    character_dilated_eta (cubicDilation_pos (3*M)) ds (cubicDilation_level np nine)
  let H : Functions (3*M) := Additive.ofMul (Units.mk0 h nh)
  have ch : IsTranslationCharacter M (E (h^3)) 1 := character_rational_cube three H
  have e : IsTranslationCharacter M (E f.toMul.val) ((upperDifference three)^i.val) := by
    rw [fac,map_mul,map_mul,map_mul,map_pow E _ i.val,map_pow E _ k.val]
    simpa only [one_mul,one_pow,mul_one] using
      character_product (character_product (character_product cc (character_natpow ub i.val)) (character_natpow uc k.val)) ch
  have hi := upperDifference_pow_eq_one mp three (character_unique ((map_ne_zero E).mpr f.toMul.ne_zero) e trivial)
  refine ⟨k,c,h,nc,nh,?_⟩
  simpa only [hi,ZMod.val_zero,pow_zero,mul_one] using fac

end OggCES.J0.CubicDescent
