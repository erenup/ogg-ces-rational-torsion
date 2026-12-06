import OggCES.DyadicCharacterUniversality
import OggCES.JRamification

/-! # The quartic multiplier of η⁶ and the sign of E₆/η¹² -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane ModularForm EisensteinSeries ModularGroup Function
open scoped MatrixGroups

private def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem iUnit_four : iUnit^4=1 := by
  apply Units.ext
  change Complex.I^4=1
  rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]
  norm_num

/-- The quartic exponent evaluated at i. -/
def etaSixCharacter : SL(2,ℤ) →* ℂˣ := (evaluateFourthRoot iUnit iUnit_four).comp psiTwo

private theorem eta_six_T (z : ℍ) : eta ((T • z : ℍ):ℂ)^6 = Complex.I * eta z^6 := by
  let u := Complex.exp (2*Real.pi*Complex.I/24)
  have phase : u^6 = Complex.I := by
    calc
      u^6 = Complex.exp ((Real.pi:ℂ)/2*Complex.I) := by
        rw [show u = Complex.exp (2*Real.pi*Complex.I/24) from rfl,← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = Complex.I := Complex.exp_pi_div_two_mul_I
  have shift : ((T • z : ℍ):ℂ) = z+1 := by rw [modular_T_smul,coe_vadd,Complex.ofReal_one,add_comm]
  have per : Periodic.qParam 1 ((z:ℂ)+1) = Periodic.qParam 1 z := by
    simp [Periodic.qParam,mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I]
  have lead : Periodic.qParam 24 ((z:ℂ)+1) = u * Periodic.qParam 24 z := by
    unfold Periodic.qParam u
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have trans : eta ((T • z : ℍ):ℂ) = u * eta z := by
    simp only [shift,eta,eta_q,lead,per,mul_assoc]
  rw [trans,mul_pow,phase]

private theorem eta_six_S (z : ℍ) : eta ((S • z : ℍ):ℂ)^6 = Complex.I * (z:ℂ)^3 * eta z^6 := by
  have sixth (w : ℂ) (nz : w ≠ 0) : Complex.sqrt w ^ 6 = w^3 := by
    rw [sqrt_eq_exp nz,← Complex.exp_nat_mul]
    ring_nf
    rw [show Complex.log w * 3 = (3:ℕ)*Complex.log w by ring,Complex.exp_nat_mul,Complex.exp_log nz]
  have sz : ((S • z : ℍ):ℂ) = -1/(z:ℂ) := by
    rw [modular_S_smul]
    change (-(z:ℂ))⁻¹ = -1/(z:ℂ)
    simp [div_eq_mul_inv]
  have eqn := eta_comp_eq_csqrt_I_inv z.im_pos
  change eta (-1/(z:ℂ)) = (Complex.sqrt Complex.I)⁻¹*(Complex.sqrt z*eta z) at eqn
  rw [sz,eqn,mul_pow,mul_pow,inv_pow,sixth _ Complex.I_ne_zero,sixth _ z.ne_zero]
  have unit : (Complex.I^3)⁻¹ = Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ]
    exact congrArg Units.val iUnit_four
  rw [unit,mul_assoc]

private theorem denom_product (g h : SL(2,ℤ)) (z : ℍ) :
    denom (g*h : SL(2,ℤ)) z = denom g (h • z : ℍ) * denom h z := by
  have pos : 0 < (h : GL (Fin 2) ℝ).det.val := by simp
  simpa [UpperHalfPlane.σ,pos] using denom_cocycle_σ (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z

/-- The full weight-three transformation, for every integral modular matrix. -/
theorem eta_six_transform (g : SL(2,ℤ)) : ∀ z : ℍ,
    eta ((g • z : ℍ):ℂ)^6 = (etaSixCharacter g:ℂ) * denom g z^3 * eta z^6 := by
  have mem : g ∈ Subgroup.closure ({S,T} : Set SL(2,ℤ)) :=
    SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem a ha =>
    rcases ha with rfl | h
    · have c : (etaSixCharacter S:ℂ) = Complex.I := by
        change Complex.I^(quarticExponent S).val=Complex.I
        rw [quartic_S]
        exact pow_one _
      intro z
      have ds : denom S z = (z:ℂ) := by
        change (S 1 0:ℂ)*z+(S 1 1:ℂ)=_
        norm_num [S]
      rw [c,ds]
      exact eta_six_S z
    obtain rfl : a=T := h
    have c : (etaSixCharacter T:ℂ) = Complex.I := by
      change Complex.I^(quarticExponent T).val=Complex.I
      rw [quartic_T]
      exact pow_one _
    intro z
    have dt : denom T z = 1 := by
      change (T 1 0:ℂ)*z+(T 1 1:ℂ)=_
      norm_num [T]
    rw [c,dt,one_pow,mul_one]
    exact eta_six_T z
  | one => intro; simp [denom]
  | mul g h _ _ ih jh =>
    intro z
    rw [mul_smul,ih,jh,denom_product,map_mul,Units.val_mul,mul_pow]
    ring
  | inv g _ ih =>
    intro z
    let w := g⁻¹ • z
    have e := ih w
    change eta ((g • g⁻¹ • z : ℍ):ℂ)^6 = (etaSixCharacter g:ℂ) * denom g w^3 * eta w^6 at e
    rw [smul_inv_smul] at e
    have dp : denom (g⁻¹ : SL(2,ℤ)) z ^ 3 * denom g w ^ 3 = 1 := by
      dsimp only [w]
      rw [← mul_pow,mul_comm,← denom_product g (g⁻¹ : SL(2,ℤ)) z,mul_inv_cancel]
      simp [denom]
    rw [map_inv,Units.val_inv_eq_inv_val]
    calc
      eta ((g⁻¹ • z : ℍ):ℂ)^6 =
          (etaSixCharacter g:ℂ)⁻¹ * ((etaSixCharacter g:ℂ) * (denom (g⁻¹ : SL(2,ℤ)) z^3 * denom g w^3) * eta w^6) := by
            rw [dp,mul_one,inv_mul_cancel_left₀ (Units.ne_zero _)]
      _ = _ := by rw [e]; ring

/-- The analytic root of the shifted modular invariant in the paper. -/
def gammaThree (z : ℍ) : ℂ := E₆ z / eta z^12

theorem gammaThree_square (z : ℍ) : gammaThree z^2 = analyticJ z - 1728 := by
  rw [j_sub_1728]
  simp only [gammaThree,discriminant,div_pow,← pow_mul]

theorem gammaThree_transform (g : SL(2,ℤ)) (z : ℍ) :
    gammaThree (g • z) = (signCharacter ℂ g:ℂ) * gammaThree z := by
  have square : (etaSixCharacter g:ℂ)^2 = (signCharacter ℂ g:ℂ) := by
    change (Complex.I^(quarticExponent g).val)^2=(-1:ℂ)^(quarticExponent g).val
    rw [← pow_mul,Nat.mul_comm,pow_mul,Complex.I_sq]
  have sign : (signCharacter ℂ g:ℂ)^2=1 := by
    change ((-1:ℂ)^(quarticExponent g).val)^2=1
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp
  have e6 : E₆ (g • z) = denom g z ^ 6 * E₆ z := by
    have e := (ModularForm.slash_action_eq'_iff _ _ _ _).mp (congrFun (E₆.slash_action_eq' _ ⟨g,rfl⟩) z)
    simpa [denom_apply] using e
  have eta12 : eta ((g • z : ℍ):ℂ)^12 = (signCharacter ℂ g:ℂ)*denom g z^6*eta z^12 := by
    rw [show 12=6*2 by decide,pow_mul,eta_six_transform,mul_pow,mul_pow,square,← pow_mul,← pow_mul]
  unfold gammaThree
  rw [e6,eta12]
  field_simp [denom_ne_zero g z,eta_ne_zero z.im_pos,(signCharacter ℂ g).ne_zero]
  linear_combination -(E₆ z) * sign

end OggCES.J0.DyadicCharacter
