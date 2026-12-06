import OggCES.DyadicEtaTransformation
import OggCES.CDTIharaAmalgam

/-! # The eta correction at a divisor congruent to three modulo four -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup ModularGroup UpperHalfPlane ModularForm
open scoped MatrixGroups

/-- Dilation by t ≡ −1 mod 4 negates the quartic exponent. -/
theorem quartic_dilation_neg {t : ℕ} (rt : (t:ZMod 4) = -1) {g h : SL(2,ℤ)}
    (rel : DilationRel t g h) : quarticExponent h = -quarticExponent g := by
  obtain ⟨aa,bb,cc,dd⟩ := rel
  have b : (h 0 1 : ZMod 4) = -(g 0 1 : ZMod 4) := by
    simpa [rt] using congrArg (Int.castRingHom (ZMod 4)) bb
  have c : (g 1 0 : ZMod 4) = -(h 1 0 : ZMod 4) := by
    simpa [rt] using congrArg (Int.castRingHom (ZMod 4)) cc
  have twist := quartic_determinant_twist (g:=g) (h:=h) (-1)
    (congrArg (Int.castRingHom (ZMod 4)) aa) (by simpa using b) (by simp [c])
    (congrArg (Int.castRingHom (ZMod 4)) dd)
  simpa using twist

/-- For t ≡ 3 mod 4 the sixth power of η(z)/η(tz) transforms on Γ₀(t)
by the sign character, including when t is composite. -/
theorem eta_ratio_six_sign {t : ℕ} (tp : 0 < t) (rt : (t:ZMod 4) = -1)
    {g : SL(2,ℤ)} (level : g ∈ Gamma0 t) (z : ℍ) :
    (eta ((g • z : ℍ):ℂ)/eta ((t:ℂ)*(g • z : ℍ)))^6 =
      (signCharacter ℂ g:ℂ) * (eta z/eta ((t:ℂ)*z))^6 := by
  obtain ⟨h,⟨_,rel⟩,_⟩ := dilation_existsUnique (M:=1) tp g (by simpa using level)
  have neg : psiTwo h = (psiTwo g)⁻¹ := congrArg Multiplicative.ofAdd (quartic_dilation_neg rt rel)
  have ch : etaSixCharacter h = (etaSixCharacter g)⁻¹ := by
    simp only [etaSixCharacter,MonoidHom.comp_apply,neg,map_inv]
  let w := dilatePoint t tp z
  have den : denom h w = denom g z := by
    change (h 1 0:ℂ)*((t:ℂ)*z)+h 1 1 = (g 1 0:ℂ)*z+g 1 1
    rw [rel.2.2.1,rel.2.2.2]
    push_cast
    ring
  have e := eta_six_transform h w
  rw [show h • w = dilatePoint t tp (g • z) from (CDT.Ihara.dilation_smul tp rel z).symm,ch,Units.val_inv_eq_inv_val,den] at e
  change eta ((t:ℂ)*(g • z : ℍ))^6 = (etaSixCharacter g:ℂ)⁻¹ * denom g z^3 * eta ((t:ℂ)*z)^6 at e
  have square : (etaSixCharacter g:ℂ)^2 = (signCharacter ℂ g:ℂ) := by
    change (Complex.I^(quarticExponent g).val)^2=(-1:ℂ)^(quarticExponent g).val
    rw [← pow_mul,Nat.mul_comm,pow_mul,Complex.I_sq]
  have nz : eta ((t:ℂ)*z) ≠ 0 := eta_ne_zero w.im_pos
  rw [div_pow,div_pow,eta_six_transform,e,← square]
  field_simp [denom_ne_zero g z,(etaSixCharacter g).ne_zero,nz]

/-- Multiplying the analytic root of j−1728 by the eta correction gives an
invariant function at every such level. -/
theorem corrected_gammaThree_invariant {t : ℕ} (tp : 0 < t) (rt : (t:ZMod 4) = -1)
    {g : SL(2,ℤ)} (level : g ∈ Gamma0 t) (z : ℍ) :
    gammaThree (g • z) * (eta ((g • z : ℍ):ℂ)/eta ((t:ℂ)*(g • z : ℍ)))^6 =
      gammaThree z * (eta z/eta ((t:ℂ)*z))^6 := by
  have sign : (signCharacter ℂ g:ℂ)^2=1 := by
    change ((-1:ℂ)^(quarticExponent g).val)^2=1
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp
  rw [gammaThree_transform,eta_ratio_six_sign tp rt level]
  linear_combination gammaThree z * (eta z/eta ((t:ℂ)*z))^6 * sign

end OggCES.J0.DyadicCharacter
