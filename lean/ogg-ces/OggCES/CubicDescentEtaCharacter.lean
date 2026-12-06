import OggCES.CubicTranslationCharacter
import OggCES.CubicRationalFactors
import OggCES.CDTIharaAmalgam

/-! # The upper character of the divided eta quotient -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier CongruenceSubgroup ModularGroup Matrix
open scoped MatrixGroups

private theorem unique_before_dilation {r : ℕ} (rp : 0<r) {g h k : SL(2,ℤ)}
    (a : DilationRel r g k) (b : DilationRel r h k) : g=h := by
  have top := mul_left_cancel₀ (show (r:ℤ) ≠ 0 by exact_mod_cast rp.ne') (a.2.1.symm.trans b.2.1)
  ext i j
  fin_cases i <;> fin_cases j
  · exact a.1.symm.trans b.1
  · exact top
  · exact a.2.2.1.trans b.2.2.1.symm
  · exact a.2.2.2.symm.trans b.2.2.2

private def liftElement {M r : ℕ} (rp : 0<r) (k : descentSubgroup M r) : Gamma0 (r*M) :=
  let e := (mem_descentSubgroup_iff_lift rp.ne' k.val).mp k.property
  ⟨e.choose,e.choose_spec.1⟩

private theorem lift_rel {M r : ℕ} (rp : 0<r) (k : descentSubgroup M r) :
    DilationRel r (liftElement rp k).val k.val :=
  ((mem_descentSubgroup_iff_lift rp.ne' k.val).mp k.property).choose_spec.2

/-- Conjugation by the inverse coordinate dilation on the actual integral groups. -/
def liftHom {M r : ℕ} (rp : 0<r) : descentSubgroup M r →* Gamma0 (r*M) where
  toFun := liftElement rp
  map_one' := Subtype.ext (unique_before_dilation rp (lift_rel rp 1) (by simp [DilationRel]))
  map_mul' k h := Subtype.ext (unique_before_dilation rp (lift_rel rp (k*h))
    (CDT.Ihara.dilation_relation_mul (lift_rel rp k) (lift_rel rp h)))

private def atThree (M : ℕ) : Gamma0 (3*M) →* Gamma0 3 := Subgroup.inclusion (by
  intro g hg
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
  exact (show ((3:ℕ):ℤ) ∣ ((3*M:ℕ):ℤ) by exact_mod_cast dvd_mul_right 3 M).trans hg)

/-- The character φ_b of Γ′ in the convention of the geometric left action. -/
def phiB (M : ℕ) : descentSubgroup M 3 →* MuThree :=
  ((thetaB.comp (atThree M)).comp (liftHom (by decide : 0<3)))⁻¹

theorem phiB_exponent {M : ℕ} (three : 3 ∣ M) (k : descentSubgroup M 3) :
    exponent (phiB M k) = (((k.val 0 1 / 3 : ℤ) : ZMod 3) * k.val 1 1) := by
  let g := liftHom (by decide : 0<3) k
  have rel : DilationRel 3 g.val k.val := lift_rel (by decide) k
  have c : (k.val 1 0 : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((show (3:ℤ) ∣ (M:ℤ) by exact_mod_cast three).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp k.property.1)))
  change (exponentRoot.symm ((exponentRoot (combination (M:=3) (by decide) dvd_rfl (-1) (-1) (atThree M g)))⁻¹)).toAdd = _
  rw [map_inv,exponentRoot.symm_apply_apply,toAdd_inv,combination_apply]
  change -((-1:ZMod 3)*(g.val 0 1*g.val 1 1)+ (-1)*(((g.val 1 0 / 3 : ℤ):ZMod 3)*g.val 0 0)) = _
  have lo : g.val 1 0 / 3 = k.val 1 0 := by rw [rel.2.2.1]; omega
  have up : k.val 0 1 / 3 = g.val 0 1 := by rw [rel.2.1]; omega
  rw [lo,c,up,rel.2.2.2]
  ring

theorem divide_scalar {r : ℕ} (rp : 0<r) (u : MuThree) :
    towerDivide rp (towerScalar u) = towerScalar u := by
  apply Subtype.ext
  change divideHahn rp (towerScalar u).val = (towerScalar u).val
  rw [towerScalar_val]
  exact HahnSeries.embDomainRingHom_C

theorem divided_eta_multiplier (M : ℕ) :
    Multiplier _ (towerDivide (by decide : 0<3) etaGenerator.value) (phiB M) := by
  intro k
  let rp : 0<3 := by decide
  let g := liftHom rp k
  have rel : DilationRel 3 g.val k.val := lift_rel rp k
  change modularSlash k.val⁻¹ (towerDivide rp etaGenerator.value) = _
  rw [← divide_slash rp (CDT.Ihara.dilation_relation_inv rel)]
  have e := etaGenerator_slash ((atThree M g)⁻¹)
  change modularSlash g.val⁻¹ etaGenerator.value = _ at e
  rw [e,map_mul,divide_scalar]
  change towerScalar (thetaB ((atThree M g)⁻¹)) * _ = towerScalar ((thetaB (atThree M g))⁻¹) * _
  rw [map_inv]

/-- The class c_T(u_b) equals T.φ_b − φ_b in additive notation. -/
theorem character_eta {M : ℕ} (mp : 0<M) (three : 3 ∣ M) :
    IsTranslationCharacter M (towerDivide (by decide : 0<3)
      (fieldEmbedding (3*M) (rationalEtaCube (Nat.mul_pos (by decide : 0<3) mp) (dvd_mul_right 3 M))))
      (((phiB M).comp (conjugate three (translation M)⁻¹))/(phiB M)) := by
  rw [embedding_etaCube,map_pow]
  exact character_of_cube three (divided_eta_multiplier M)

end OggCES.J0.CubicDescent
