import OggCES.CubicDeepEtaUnit
import OggCES.EtaEightCharacter

/-! # The transformation law for the shallow eta correction at infinity -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CubicCharacter ModularForm UpperHalfPlane Matrix CongruenceSubgroup CongruenceFourier ModularGroup
open scoped MatrixGroups

/-- A weight-zero eta quotient has the ratio of the two cubic multipliers
for integral matrices related by dilation. -/
theorem eta_ratio_multiplier {s : ℕ} (sp : 0 < s) {g h : SL(2,ℤ)} (rel : DilationRel s g h) (z : ℍ) :
    (eta ((g • z : ℍ):ℂ)/eta ((s:ℂ)*(g • z : ℍ)))^8 =
      (((thetaTwo h / thetaTwo g).val : ℂ))*(eta z/eta ((s:ℂ)*z))^8 := by
  let w := dilatePoint s sp z
  have den : (h 1 0 : ℂ)*w + h 1 1 = (g 1 0 : ℂ)*z + g 1 1 := by
    change (h 1 0 : ℂ)*((s:ℂ)*z)+h 1 1 = _
    rw [rel.2.2.1,rel.2.2.2]
    push_cast
    ring
  have b := eta_eighth_transform h w
  rw [← CDT.Ihara.dilation_smul sp rel, den] at b
  have a := eta_eighth_transform g z
  let D := ((g 1 0 : ℂ)*z + g 1 1)^4
  have dn : D ≠ 0 := pow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z)
  have bg : ((thetaTwo g).val : ℂ) ≠ 0 := Units.ne_zero _
  have bh : ((thetaTwo h).val : ℂ) ≠ 0 := Units.ne_zero _
  rw [div_pow, div_pow, Subgroup.coe_div, Units.val_div_eq_div_val]
  change _ / eta (dilatePoint s sp (g • z))^8 = (((thetaTwo h).val:ℂ)/((thetaTwo g).val:ℂ)) *
    (eta z^8/eta w^8)
  rw [show eta ((g • z : ℍ):ℂ)^8 = D*eta z^8 / ((thetaTwo g).val:ℂ) from
    (eq_div_iff bg).mpr ((mul_comm ..).trans a),
    show eta (dilatePoint s sp (g • z))^8 = D*eta w^8 / ((thetaTwo h).val:ℂ) from
    (eq_div_iff bh).mpr ((mul_comm ..).trans b)]
  field_simp [dn,bg,bh,eta_ne_zero w.im_pos]

private theorem theta_diagonal {g : SL(2,ℤ)} (mem : g ∈ descentSubgroup 3 3) : thetaTwo g = 1 := by
  have e : modularCharacter g = 1 := (kernel_iff (by decide : 3 ∣ 3) ⟨g,mem.1⟩).mpr mem
  change exponentRoot (Multiplicative.ofAdd ((-1 : ZMod 3) * (modularCharacter g).toAdd)) = 1
  rw [e,toAdd_one,mul_zero]
  exact map_one exponentRoot

/-- The eta quotient at arguments 3z and 3sz is invariant at every level divisible by 9s. -/
theorem shallow_eta_invariant {N s : ℕ} (sp : 0 < s) (lev : 9*s ∣ N) {g : SL(2,ℤ)} (hg : g ∈ Gamma0 N)
    (z : ℍ) : (eta (3*(g • z : ℍ) : ℂ)/eta (((3*s:ℕ):ℂ)*(g • z : ℍ)))^8 =
      (eta (3*(z:ℂ))/eta (((3*s:ℕ):ℂ)*z))^8 := by
  have atlev : g ∈ Gamma0 (3*(s*3)) := GoodHecke.lower_iff.mpr
    ((Int.natCast_dvd_natCast.mpr (by simpa [show 3*(s*3) = 9*s by ring] using lev)).trans (GoodHecke.lower_iff.mp hg))
  obtain ⟨h,⟨mh,rh⟩,_⟩ := dilation_existsUnique (by decide : 0 < 3) g atlev
  obtain ⟨k,⟨mk,rk⟩,_⟩ := dilation_existsUnique sp h mh.1
  have vh : h ∈ descentSubgroup 3 3 := ⟨GoodHecke.lower_iff.mpr
    ((Int.natCast_dvd_natCast.mpr (dvd_mul_left 3 s)).trans (GoodHecke.lower_iff.mp mh.1)),mh.2⟩
  have vk : k ∈ descentSubgroup 3 3 := ⟨mk.1,by simp [rk.2.1, mh.2]⟩
  have e := eta_ratio_multiplier sp rk (dilatePoint 3 (by decide) z)
  rw [theta_diagonal vh,theta_diagonal vk,div_one,← CDT.Ihara.dilation_smul (by decide : 0 < 3) rh] at e
  simpa only [dilatePoint,Subgroup.coe_one,Units.val_one,one_mul,Nat.cast_mul,Nat.cast_ofNat,
    mul_assoc,mul_left_comm] using e

/-- At argument z/3 the correcting eta quotient is an eigenfunction of translation. -/
theorem shallow_eta_translation {s : ℕ} (sp : 0 < s) (z : ℍ) :
    (eta ((T⁻¹ • z : ℍ):ℂ)/eta ((s:ℂ)*(T⁻¹ • z : ℍ)))^8 =
    (((thetaTwo (T^(-(s:ℤ))) / thetaTwo T⁻¹).val : ℂ))*(eta z/eta ((s:ℂ)*z))^8 := by
  apply eta_ratio_multiplier sp
  have trans (v : ℤ) : DilationRel s (T^v) (T^((s:ℤ)*v)) := by simp [DilationRel,coe_T_zpow]
  simpa only [_root_.zpow_neg_one,mul_neg_one] using trans (-1)

end OggCES.J0.CubicDescent
