import OggCES.CubicDiscriminantPair
import OggCES.CubicCorrectionDescent
import OggCES.DeepCubicTowerPattern
import OggCES.CubicNormThreeSplit

/-! # The cubic class of j at levels with a divisor congruent to two modulo three -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IntegralFourier FourierDivisor CongruenceFourier CubicCharacter PadicDisc TernaryUnits LargePrime

private theorem constant_order (N : ℕ) (c : ℚˣ) :
    cuspOrder (Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)) = 0 := by
  change (JFourier.asLaurent ℂ ((c.val:ℚ):K)).order = 0
  rw [map_ratCast,← map_ratCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) c.val,HahnSeries.order_C]

private theorem splits_j_at_inert {s : ℕ} (sp : 0 < s) (res : (s:ZMod 3)=2) :
    Splits (openDivisor sp.ne') 3 (jUnit s) := by
  obtain ⟨f,_,df,of',pf⟩ := discriminant_pair_unit sp (dvd_refl s)
  have nt : ¬3 ∣ s := fun d ↦ (by decide : (0:ZMod 3) ≠ 2) (((ZMod.natCast_eq_zero_iff s 3).mpr d).symm.trans res)
  have inside : Allowed (openDivisor sp.ne') 3 f := ⟨0,by rw [df,nsmul_zero]⟩
  obtain ⟨i,k,c,h,di,nc,nh,fac⟩ := kernel_away_from_nine sp (fun d ↦ nt ((by decide : 3 ∣ 9).trans d))
    _ f.toMul.ne_zero ((tower_cube_iff_zero sp f inside).mpr pf)
  let u := Units.mk0 c nc
  let C := Additive.ofMul (Units.map (algebraMap ℚ (jField s)).toMonoidHom u)
  let H := Additive.ofMul (Units.mk0 h nh)
  have feq : f = C + k.val • jUnit s + 3 • H := by
    apply Additive.toMul.injective
    apply Units.ext
    change f.toMul.val = (c:jField s)*rationalJ s^k.val*h^3
    simpa only [di nt,ZMod.val_zero,pow_zero,mul_one] using fac
  have dc : openDivisor sp.ne' C = 0 := rational_constant_open_divisor sp u
  have du : openDivisor sp.ne' (f-C) = 0 := by rw [map_sub,df,dc,sub_zero]
  have nz : k.val ≠ 0 := by
    intro z
    have e := congrArg (cuspOrderHom s) feq
    rw [z,zero_nsmul,add_zero,map_add,map_nsmul] at e
    change cuspOrder f = cuspOrder C + 3 • cuspOrder H at e
    rw [of', show cuspOrder C = 0 from constant_order s u,zero_add,nsmul_eq_mul] at e
    have eqmod := congrArg (Int.castRingHom (ZMod 3)) e
    have wrong : (2:ZMod 3)-1 = 0 := by simpa [res,show (3:ZMod 3)=0 by decide] using eqmod
    exact (by decide : (2:ZMod 3)-1 ≠ 0) wrong
  have lt := ZMod.val_lt k
  rcases (show k.val = 1 ∨ k.val = 2 by omega) with one | two
  · refine ⟨f-C,-H,du,?_⟩
    rw [feq,one,one_nsmul]
    abel
  · refine ⟨2 • (f-C),- (2 • H) - jUnit s,by rw [map_nsmul,du,nsmul_zero],?_⟩
    rw [feq,two]
    abel

/-- At every multiple of a positive s ≡ 2 mod 3, j is a rational modular unit
times a cube. The discriminant quotient detects the nonzero j-class in Lemma K at s. -/
theorem splits_j_of_inert_divisor {N s : ℕ} (np : 0 < N) (div : s ∣ N) (res : (s:ZMod 3)=2) :
    Splits (openDivisor np.ne') 3 (jUnit N) := by
  have sp := Nat.pos_of_dvd_of_pos div np
  obtain ⟨u,h,du,eqn⟩ := splits_j_at_inert sp res
  let P := Forgetful.pullFunctions div
  have j : P (jUnit s) = jUnit N := rfl
  refine ⟨P u,P h,?_,?_⟩
  · change openDivisor np.ne' (Forgetful.pullFunctions div u) = 0
    rw [Forgetful.pull_principal sp.ne' np.ne',du,map_zero]
  · rw [← j,eqn,map_add,map_nsmul]

end OggCES.J0.CubicDescent
