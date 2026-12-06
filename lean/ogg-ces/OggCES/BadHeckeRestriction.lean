import OggCES.HeckeDividedBranches

/-! The r translated analytic embeddings agree exactly on the dilation
image of the lower rational function field. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open UpperHalfPlane Function Filter HeckeBranches
open scoped MatrixGroups Topology

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N) (z : ℍ)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))

theorem dilation_second :
    Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) (second hn) = second hb := by
  let jN : IntegralFourier.jField N := ⟨_,IntegralFourier.jField_generator hn.ne' (dvd_refl N)⟩
  change Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) (FourierDivisor.function hn.ne' jN) = _
  rw [Degeneracy.inclusion_function]
  apply Subtype.ext
  change (JFourier.asLaurent ℚ) (IntegralFourier.substitute r _ (IntegralFourier.substitute N _ IntegralFourier.j)) = _
  rw [IntegralFourier.substitute_mul]; rfl

theorem dilation_first :
    Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) (first hn) =
      ⟨_,JFourier.intermediate_j_mem (r*N) (hb).ne' (hp).ne_zero (dvd_mul_right r N)⟩ :=
  Subtype.ext (Degeneracy.inclusion_X _ _ _ _)

theorem times_divided (j : ZMod r) (w : ℍ) :
    dilatePoint r (hp).pos (GoodHecke.divided r (hp).pos j.val w) = (translate N j).val • w := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast (hp).ne_zero
  simp [translate,dilatePoint,GoodHecke.divided,nr,mul_div_cancel₀]
  simp only [ZMod.cast_eq_val,Complex.ofReal_natCast]

theorem times_twice (w : ℍ) : dilatePoint (r*N) hb w = dilatePoint N hn (dilatePoint r (hp).pos w) := by
  apply UpperHalfPlane.ext
  change (((r*N:ℕ):ℂ)*w) = N*(r*(w:ℂ))
  push_cast
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem restrict_divided (j : ZMod r) :
    (dividedBranch hn z j).comp (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))) =
      rational hn z 1 := by
  apply field_ext hn
  · apply Subtype.ext
    rw [RingHom.comp_apply,dilation_first,first_germ]
    rw [dividedBranch_value hn z j _ (analyticJ ∘ dilatePoint r (hp).pos) (by
      simpa only [Function.comp_def,one_smul] using intermediate_germ hb _ 1 (hp).pos (dvd_mul_right r N))]
    apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
    funext w
    simp only [comp_apply,times_divided (N := N),analyticJ_invariant]
  · apply Subtype.ext
    rw [RingHom.comp_apply,dilation_second,second_germ]
    rw [dividedBranch_value hn z j _ (analyticJ ∘ dilatePoint (r*N) hb) (by
      simpa only [Function.comp_def,one_smul] using second_germ hb _ 1)]
    apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
    funext w
    simp only [comp_apply,times_twice hn,times_divided (N := N),one_smul,analyticJ_dilate_invariant hn (translate N j).property]

end OggCES.J0.BadHecke
