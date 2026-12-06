module
public import OggCES.CDTDiskReflection
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

/-! Circle inversions in the geodesic sides of a disk polygon. The center
pair condition includes ideal sides tangent at points of the unit circle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Metric Complex
open scoped ComplexConjugate

def sidePower (c z : ℂ) : ℝ := normSq (z-c) - (normSq c-1)
def sideReflection (c z : ℂ) : ℂ := c + ((normSq c-1 : ℝ):ℂ)/conj (z-c)

theorem side_power_formula (c z : ℂ) :
    sidePower c z = 1+normSq z-2*(c*conj z).re := by
  simp [sidePower,normSq_apply,mul_re]; ring

private theorem side_ne {c z : ℂ} (hc : 1<‖c‖) (hz : ‖z‖<1) : z-c≠0 :=
  sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge hc.le) (e ▸ hz))

theorem side_fraction {c z : ℂ} (nz : z-c≠0) :
    sideReflection c z = (c*conj z-1)/conj (z-c) := by
  have nq : conj (z-c)≠0 := (map_ne_zero _).mpr nz
  rw [sideReflection,add_div' _ _ _ nq,div_left_inj₀ nq]
  simp only [map_sub,ofReal_sub,ofReal_one,← mul_conj]
  ring

theorem side_norm_identity {c z : ℂ} (nz : z-c≠0) :
    (normSq (sideReflection c z)-normSq z)*normSq (z-c) = (1-normSq z)*sidePower c z := by
  have pos := normSq_pos.mpr nz
  rw [side_fraction nz]
  simp only [map_div₀,normSq_conj]
  field_simp
  simp [sidePower,normSq_apply,mul_re,mul_im]
  ring

theorem side_power_image {c z : ℂ} (nz : z-c≠0) :
    sidePower c (sideReflection c z)*normSq (z-c) = -(normSq c-1)*sidePower c z := by
  have pos := normSq_pos.mpr nz
  simp only [sidePower,sideReflection,add_sub_cancel_left,map_div₀,normSq_conj,normSq_ofReal]
  field_simp
  ring

theorem side_fixed {c z : ℂ} (nz : z-c≠0) (edge : sidePower c z=0) :
    sideReflection c z=z := by
  have rad : normSq c-1=normSq (z-c) := (sub_eq_zero.mp edge).symm
  simp only [sideReflection,rad,← mul_conj]
  rw [mul_div_cancel_right₀ _ ((map_ne_zero _).mpr nz)]
  ring

theorem side_disjoint {c d z : ℂ} (apart : ‖c+d‖≤2) (small : ‖z‖<1)
    (h : sidePower c z≤0) : 0<sidePower d z := by
  have estimate := Complex.re_le_norm ((c+d)*conj z)
  rw [norm_mul,norm_conj,add_mul,add_re] at estimate
  have ub := mul_le_mul_of_nonneg_right apart (norm_nonneg z)
  rw [side_power_formula,normSq_eq_norm_sq] at h ⊢
  nlinarith [sq_pos_of_pos (sub_pos.mpr small)]

/-- An orthogonal-circle reflection system for any finite family of centers
outside the disk with pairwise disjoint closed caps in its interior. -/
def geodesicMirrors {I : Type*} (c : I → ℂ) (outside : ∀ i, 1<‖c i‖)
    (apart : ∀ i j, i≠j → ‖c i+c j‖≤2) : DiskMirrors I where
  cap i := {z | sidePower (c i) z≤0}
  active i := {z | sidePower (c i) z<0}
  reflect i := sideReflection (c i)
  active_subset i := fun z hz ↦ (show sidePower (c i) z<0 from hz).le
  closed_cap i _ _ := isClosed_closedBall.inter (isClosed_le (by unfold sidePower; fun_prop) continuous_const)
  continuous_reflect i := by
    unfold sideReflection
    apply continuousOn_const.add
    apply continuousOn_const.div
    · fun_prop
    · exact fun z hz ↦ (map_ne_zero _).mpr (side_ne (outside i) (mem_ball_zero_iff.mp hz))
  decrease i z hz cap := by
    have nz := side_ne (outside i) hz
    have eqn := side_norm_identity nz
    have hp := normSq_pos.mpr nz
    have sz : 0<1-normSq z := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    have prod := mul_nonpos_of_nonneg_of_nonpos sz.le cap
    rw [← eqn] at prod
    have le := nonpos_of_mul_nonpos_left prod hp
    rw [sub_nonpos,normSq_eq_norm_sq,normSq_eq_norm_sq] at le
    nlinarith [norm_nonneg z,norm_nonneg (sideReflection (c i) z)]
  fixed_of_norm_eq i z hz _ e := by
    have nz := side_ne (outside i) hz
    have eqn := side_norm_identity nz
    have ss : normSq (sideReflection (c i) z) = normSq z := by simp only [normSq_eq_norm_sq,e]
    rw [ss,sub_self,zero_mul] at eqn
    apply side_fixed nz
    exact (mul_eq_zero.mp eqn.symm).resolve_left (by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z])
  disjoint_cap i j ij z hz ci cj := (not_lt_of_ge cj) (side_disjoint (apart i j ij) hz ci)
  leaves_active i z hz ci := by
    intro vi
    have nz := side_ne (outside i) hz
    have eqn := side_power_image nz
    have rad : 0<normSq (c i)-1 := by rw [normSq_eq_norm_sq]; nlinarith [outside i]
    have neg := mul_neg_of_neg_of_pos vi (normSq_pos.mpr nz)
    have pos := mul_pos_of_neg_of_neg (neg_lt_zero.mpr rad) ci
    linarith

end OggCES.CDT.Schwarz

