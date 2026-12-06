import OggCES.FourierFricke
import OggCES.BadHeckeRestriction

/-! The Fricke involution conjugates the two rational degeneracy maps. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open UpperHalfPlane Function Filter HeckeBranches FourierFricke
open scoped MatrixGroups Topology

variable {N r : ℕ} [Fact r.Prime] (hn : 0 < N)

local notation "hb" => (level_pos r hn)
local notation "hp" => (Fact.out (p := r.Prime))
local notation "A" => GlobalTate.field ℚ N hn.ne'
local notation "B" => GlobalTate.field ℚ (r*N) (Nat.ne_of_gt (level_pos r hn))

theorem dilate_fricke (w : ℍ) :
    dilatePoint N hn (point hb w) = ModularGroup.S • dilatePoint r (hp).pos w := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  change (N:ℂ) * -(((r*N:ℕ):ℂ)*w)⁻¹ = (-((r:ℂ)*w))⁻¹
  push_cast
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast (hp).ne_zero
  have nn : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have nw := w.ne_zero
  field_simp

theorem swap_intermediate :
    involution hb ⟨GlobalTate.jN ℚ N hn.ne',JFourier.intermediate_j_mem _ (hb).ne' hn.ne' (dvd_mul_left N r)⟩ =
      ⟨GlobalTate.jN ℚ r (hp).ne_zero,JFourier.intermediate_j_mem _ (hb).ne' (hp).ne_zero (dvd_mul_right r N)⟩ := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (rational hb z 1).injective
  change rational hb z 1 ((preimage hb z _).choose) = _
  rw [(preimage hb z _).choose_spec]
  apply Subtype.ext
  rw [germ_value hb z _ (analyticJ ∘ dilatePoint N hn) (by
    simpa only [Function.comp_def,one_smul] using intermediate_germ hb _ 1 hn (dvd_mul_left N r)),
    intermediate_germ hb z 1 (hp).pos (dvd_mul_right r N)]
  apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
  funext w
  simp only [comp_apply,dilate_fricke hn,analyticJ_invariant,one_smul]

set_option maxHeartbeats 900000 in
theorem fricke_square :
    (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).comp (involution hn).toRingHom =
      (involution hb).toRingHom.comp (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)) := by
  apply field_ext hn
  · have e : Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (first hn) = first hb :=
      RingHom.congr_fun (Forgetful.polynomial_compat hn.ne' (hb).ne' (dvd_mul_left N r)) Polynomial.X
    change Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) (involution hn (first hn)) =
      involution hb (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (first hn))
    rw [first_map,e,first_map,dilation_second]
  · have e : Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (second hn) =
        ⟨GlobalTate.jN ℚ N hn.ne',JFourier.intermediate_j_mem _ (hb).ne' hn.ne' (dvd_mul_left N r)⟩ := rfl
    change Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N)) (involution hn (second hn)) =
      involution hb (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r) (second hn))
    rw [second_map,e,swap_intermediate hn,dilation_first hn]

include hn in
theorem equal_degrees :
    @Module.finrank A B _ _ (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra.toModule =
      @Module.finrank A B _ _ (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)).toAlgebra.toModule := by
  symm
  exact @Algebra.finrank_eq_of_equiv_equiv A B _ _
    (Forgetful.inclusion hn.ne' (hb).ne' (dvd_mul_left N r)).toAlgebra A B _ _
    (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    (involution hn) (involution hb) (fricke_square hn)

theorem divided_degree [NeZero N] (bad : r ∣ N) :
    letI := (Degeneracy.inclusion hn.ne' (hb).ne' (hp).ne_zero (dvd_refl (r*N))).toAlgebra
    Module.finrank A B = r :=
  (equal_degrees hn).trans (relative_field_degree hn bad)

end OggCES.J0.BadHecke
