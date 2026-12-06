import OggCES.DyadicEtaDilation
import OggCES.EtaPairCoordinates

/-! # The rational twelfth-power eta correction -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup ModularForm UpperHalfPlane Function Filter IntegralFourier FourierDivisor
  TernaryUnits PadicDisc
open scoped MatrixGroups Manifold Topology

/-- This is the inverse of the modular unit multiplying the square in the paper. -/
def correctionEtaUnit (t : ℕ) (z : ℍ) : ℂ := (eta z / eta ((t:ℂ)*z))^12

theorem shape_of_three_mod_four {t : ℕ} (rt : (t:ZMod 4) = -1) : ∃ k, t=4*k+3 := by
  have e := congrArg ZMod.val rt
  change t%4=3 at e
  exact ⟨t/4,by omega⟩

theorem correction_unit_invariant {t : ℕ} (tp : 0 < t) (rt : (t:ZMod 4) = -1)
    {g : SL(2,ℤ)} (hg : g ∈ Gamma0 t) (z : ℍ) :
    correctionEtaUnit t (g • z) = correctionEtaUnit t z := by
  have s : (signCharacter ℂ g:ℂ)^2=1 := by
    change ((-1:ℂ)^(quarticExponent g).val)^2=1
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp
  unfold correctionEtaUnit
  rw [show 12=6*2 by decide,pow_mul,pow_mul,eta_ratio_six_sign tp rt hg,mul_pow,s,one_mul]

/-- (η(z)/η(tz))¹² is meromorphic at every cusp and is a rational modular unit
of level t. Its Euler pattern modulo two vanishes at every index. -/
theorem rational_correction_eta_unit {t : ℕ} (tp : 0 < t) (rt : (t:ZMod 4) = -1) :
    (∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm t (correctionEtaUnit t) g) 0) ∧
      ∃ u : Functions t, RationalUnit.RepresentsUnit u (correctionEtaUnit t) ∧
        openDivisor tp.ne' u = 0 ∧ rationalFourierPattern 2 t u = 0 := by
  let a := pair 1 t
  let r := fun d ↦ 12*a d
  have one : 1 ∈ t.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,tp.ne'⟩
  have top : t ∈ t.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,tp.ne'⟩
  have shape : etaProduct t r = correctionEtaUnit t := by
    funext z
    simpa [correctionEtaUnit] using pair_product one top 12 z
  have twice : (correctionEtaUnit t)^2 = etaProduct t (fun d ↦ 24*a d) := by
    funext z
    change ((eta z/eta ((t:ℂ)*z))^12)^2 = _
    rw [← pow_mul]
    simpa using (pair_product one top 24 z).symm
  have hol := shape ▸ etaProduct_holomorphic t r
  have inv : ∀ g ∈ Gamma0 t, ∀ z : ℍ, correctionEtaUnit t (g • z) = correctionEtaUnit t z :=
    fun _ hg z ↦ correction_unit_invariant tp rt hg z
  have cusps (g : SL(2,ℤ)) : MeromorphicAt (cuspGerm t (correctionEtaUnit t) g) 0 := by
    apply cusp_of_power tp (by decide : 0 < 2) hol inv g
    rw [twice]
    exact (etaProduct_order_at_gammaZero_cusp t tp g a (pair_sum one top)).1
  obtain ⟨k,hk⟩ := shape_of_three_mod_four rt
  let b : ℤ := -(2*(k:ℤ)+1)
  have ord : ∑ d ∈ t.divisors, (d:ℤ)*r d = 24*b := by
    rw [show (∑ d ∈ t.divisors, (d:ℤ)*r d) = ((1:ℤ)-(t:ℤ))*12 from weighted_pair one top (fun d ↦ (d:ℤ)) 12,hk]
    push_cast
    dsimp [b]
    ring
  obtain ⟨U,h1,series⟩ := normalizedEtaProduct_qExpansion_integral t r b ord
  have an := analyticAt_normalizedEtaProduct t r b ord
  let model := RationalUnit.comparison 2 tp
  have inv' : ∀ g ∈ Gamma0 t, ∀ z : ℍ, etaProduct t r (g • z) = etaProduct t r z := shape ▸ inv
  have cusps' : ∀ g : SL(2,ℤ), MeromorphicAt (cuspGerm t (etaProduct t r) g) 0 := shape ▸ cusps
  obtain ⟨f,hf⟩ := model.rationalLift _ b U (etaProduct_holomorphic t r) (etaProduct_ne_zero t r)
    inv' cusps' h1 an series
  refine ⟨cusps,f,shape ▸ hf.1,model.open_divisor _ _ hf (etaProduct_holomorphic t r) (etaProduct_ne_zero t r),?_⟩
  have value (z : ℍ) : normalizedEtaProduct t r b z = etaUnitAtZero t r (Periodic.qParam 1 z) := by
    rw [normalizedEtaProduct,etaProduct_eq_leading_mul_unit t r b ord]
    exact mul_div_cancel_left₀ _ (zpow_ne_zero b (Periodic.qParam_ne_zero _))
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    have eqn := (model.integral_expansion f _ hf b U h1 an series (n+1) (Nat.succ_pos n)).trans
      (padic_pattern_of_eta_qExpansion 2 U.val series value (n+1) (Nat.succ_pos n))
    rw [show etaExponent t r (n+1) = _ from pair_euler one top 12 (n+1)] at eqn
    rw [Int.cast_mul,show ((12:ℤ):ZMod 2)=0 by decide,zero_mul] at eqn
    exact eqn

end OggCES.J0.DyadicCharacter
