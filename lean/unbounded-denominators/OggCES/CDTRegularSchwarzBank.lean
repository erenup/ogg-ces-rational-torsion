module
public import OggCES.CDTRegularPolygon
public import OggCES.CDTSchwarzAcross

/-! The analytic continuation through the ordinary bank is precisely
the inversion in side zero of the regular ideal polygon. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Filter Set
open scoped ComplexConjugate Topology

private theorem disk_cayley_reflection {t u : ℝ} (tu : t*u=1) {z w : ℂ} (nz : ‖z‖<1) (nw : ‖w‖<1)
    (eqn : (1+z)/(1-z)=conj ((1+w)/(1-w))+2*(u:ℂ)*I) :
    z=sideReflection (1+(t:ℂ)*I) w := by
  have one_ne {a : ℂ} (p : ‖a‖<1) : 1-a≠0 := fun e ↦ (not_lt_of_ge (by rw [← sub_eq_zero.mp e,norm_one])) p
  have nc : 1-conj w≠0 := one_ne (by rwa [norm_conj])
  have tn : t≠0 := by intro h; simp [h] at tu
  have outside : 1<‖(1+(t:ℂ)*I:ℂ)‖ := by
    have id : normSq (1+(t:ℂ)*I)=1+t^2 := by simp [normSq_apply]; ring
    rw [normSq_eq_norm_sq] at id
    nlinarith [sq_pos_of_ne_zero tn,norm_nonneg (1+(t:ℂ)*I)]
  have dw : w-(1+(t:ℂ)*I)≠0 := sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge outside.le) (e ▸ nw))
  have dconj : conj (w-(1+(t:ℂ)*I))≠0 := (map_ne_zero _).mpr dw
  simp only [map_div₀,map_add,map_sub,map_one] at eqn
  field_simp [one_ne nz,nc] at eqn
  have simple : z-conj w=(u:ℂ)*I*((1-conj w)*(1-z)) := by linear_combination eqn/2
  have useTu : (t:ℂ)*(u:ℂ)=1 := by exact_mod_cast tu
  have cancel : (1-z)*(1-conj w)+(t:ℂ)*I*(z-conj w)=0 := calc
    _ = (1-z)*(1-conj w) + (((t:ℂ)*u)*(I^2))*((1-conj w)*(1-z)) := by rw [simple]; ring
    _ = 0 := by rw [useTu,Complex.I_sq]; ring
  rw [side_fraction dw,eq_div_iff dconj]
  simp only [map_sub,map_add,map_one,map_mul,conj_ofReal,conj_I]
  linear_combination cancel

def firstCenter (N : ℕ) (h : 2≤N) : ℂ := regularCenter (2*N) ⟨0,by omega⟩

theorem firstCenter_parameters {N : ℕ} (h : 2≤N) :
    ∃ t : ℝ, t<0 ∧ firstCenter N h=1+(t:ℂ)*I ∧
      t*((bankPhase (lower N)).im/(bankPhase (lower N)).re)=1 := by
  let θ := polygonAngle (2*N)
  have hyp : 3≤2*N := by omega
  have cp : 0<Real.cos θ := (angle_cos hyp).1
  obtain ⟨p,lt,_⟩ := angle_bounds hyp
  have sp : 0<Real.sin θ := Real.sin_pos_of_pos_of_lt_pi p (by linarith [Real.pi_pos])
  have nn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have arg : Real.pi*lower N=Real.pi/2-θ := by
    dsimp [lower,θ,polygonAngle]; push_cast; field_simp
  have phase := phase_rect (lower N)
  rw [arg,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub] at phase
  refine ⟨-Real.sin θ/Real.cos θ,div_neg_of_neg_of_pos (neg_lt_zero.mpr sp) cp,?_,?_⟩
  · unfold firstCenter regularCenter
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,circlePoint,exp_mul_I,← ofReal_cos,← ofReal_sin,
      Complex.cos_neg,Complex.sin_neg,ofReal_neg,ofReal_div]
    change (((Real.cos θ:ℂ)+ -(Real.sin θ:ℂ)*I)/(Real.cos θ:ℂ)) = _
    have ncos : (Real.cos θ:ℂ)≠0 := by exact_mod_cast cp.ne'
    field_simp [ncos]
  · rw [phase]
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,mul_one,
      zero_sub,sub_zero,add_zero]
    field_simp [cp.ne',sp.ne']

/-- The Schwarz bank agrees across the real cut with reflection in the
actual circle joining 1 and exp(−πi/N). -/
theorem bankChart_side_reflection {N : ℕ} (h : 2≤N) {x : ℝ} (hx : 1<x) :
    ∀ᶠ z : ℂ in 𝓝 (x:ℂ), bankChart N z=sideReflection (firstCenter N h) (bankChart N (conj z)) := by
  obtain ⟨t,_,center,tu⟩ := firstCenter_parameters h
  have atX : ‖bankChart N (x:ℂ)‖<1 := by
    rw [bankChart_real hx]
    exact thirdEdge_norm_lt_one h (inv_pos.mpr (zero_lt_one.trans hx)) (inv_lt_one_of_one_lt₀ hx)
  have small := (bankChart_analytic h hx).continuousAt.norm.tendsto.eventually_lt_const atX
  have conjSmall : ∀ᶠ z : ℂ in 𝓝 (x:ℂ), ‖bankChart N (conj z)‖<1 := by
    have con : Tendsto conj (𝓝 (x:ℂ)) (𝓝 (x:ℂ)) := by simpa only [conj_ofReal] using (continuous_conj.continuousAt (x:=(x:ℂ))).tendsto
    exact con.eventually small
  filter_upwards [bankChart_reflection h hx,small,conjSmall] with z eqn hz hw
  rw [center]
  exact disk_cayley_reflection tu hz hw eqn

end OggCES.CDT.Schwarz

