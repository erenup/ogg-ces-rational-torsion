module
public import OggCES.CDTPolygonCover
public import OggCES.CDTSchwarzClosedTriangle

/-! Independence of the angular sector used to reflect a triangle inverse
across radial seams. The only ambiguity away from zero lies on the two
bounding rays, where the quotient of the inverse by its argument is real. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set
open scoped ComplexConjugate

def oriented (b : Bool) (w : ℂ) := if b then conj w else w
def radial (r s : ℝ) := (r:ℂ)*circlePoint (-s)

private theorem circlePoint_pow (a : ℝ) (N : ℕ) : circlePoint a^N=circlePoint ((N:ℝ)*a) := by
  unfold circlePoint
  rw [← exp_natCast_mul,ofReal_mul,ofReal_natCast]; congr 1; ring

private theorem circlePoint_re (a : ℝ) : (circlePoint a).re=Real.cos a := by
  simp only [circlePoint,exp_mul_I,← ofReal_cos,← ofReal_sin,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]

private theorem circlePoint_im (a : ℝ) : (circlePoint a).im=Real.sin a := by
  simp only [circlePoint,exp_mul_I,← ofReal_cos,← ofReal_sin,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,zero_add,add_zero]

private theorem re_radial_pow (r s : ℝ) (b : Bool) (N : ℕ) :
    ((oriented b (radial r s))^N).re=r^N*Real.cos ((N:ℝ)*s) := by
  have id : ((radial r s)^N).re=r^N*Real.cos ((N:ℝ)*s) := by
    rw [radial,mul_pow,circlePoint_pow,← ofReal_pow]
    rw [Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,circlePoint_re,mul_neg,Real.cos_neg]
  cases b <;> simp only [oriented,ite_false,ite_true,Bool.false_eq_true,← map_pow,conj_re] <;> exact id

private theorem im_radial_pow (r s : ℝ) (N : ℕ) : ((radial r s)^N).im= -(r^N*Real.sin ((N:ℝ)*s)) := by
  rw [radial,mul_pow,circlePoint_pow,← ofReal_pow]
  rw [Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,circlePoint_im,mul_neg,Real.sin_neg,mul_neg]

/-- Two choices in the fundamental sector have the same angular coordinate.
Opposite orientations at a common nonzero point force a boundary ray. -/
theorem overlap_angles {N : ℕ} (hn : 0<N) {r s t : ℝ} (rp : 0<r)
    (ss : s∈Icc 0 (polygonAngle N)) (ts : t∈Icc 0 (polygonAngle N))
    {a b : ℂ} (ua : a^N=1) (ub : b^N=1) {o p : Bool}
    (same : a*oriented o (radial r s)=b*oriented p (radial r t)) :
    s=t ∧ (o≠p → s=0 ∨ s=polygonAngle N) := by
  have pn : (0:ℝ)<N := by exact_mod_cast hn
  have ang : (N:ℝ)*polygonAngle N=Real.pi := by unfold polygonAngle; field_simp
  have scale {x : ℝ} (hx : x∈Icc 0 (polygonAngle N)) : (N:ℝ)*x∈Icc 0 Real.pi :=
    ⟨mul_nonneg pn.le hx.1,ang ▸ mul_le_mul_of_nonneg_left hx.2 pn.le⟩
  have eqn := congrArg (fun z : ℂ ↦ z^N) same
  simp only [mul_pow,ua,ub,one_mul] at eqn
  have re := congrArg Complex.re eqn
  simp only [re_radial_pow] at re
  have eqst := mul_left_cancel₀ pn.ne' (Real.injOn_cos (scale ss) (scale ts) (mul_left_cancel₀ (pow_ne_zero _ rp.ne') re))
  refine ⟨eqst,?_⟩
  subst t
  intro different
  by_contra! interior
  have left := lt_of_le_of_ne ss.1 interior.1.symm
  have right := lt_of_le_of_ne ss.2 interior.2
  have neg : ((radial r s)^N).im<0 := by
    rw [im_radial_pow,neg_lt_zero]
    exact mul_pos (pow_pos rp _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos pn left) (ang ▸ mul_lt_mul_of_pos_left right pn))
  have ie := congrArg Complex.im eqn
  cases o <;> cases p <;> first | exact (different rfl).elim | (simp only [oriented,Bool.false_eq_true,ite_true,ite_false,← map_pow,conj_im] at ie; linarith)

structure AngularChoice (N : ℕ) (w : ℂ) where
  s : ℝ
  in_range : s∈Icc 0 (polygonAngle N)
  phase : ℂ
  root : phase^N=1
  orientation : Bool
  represents : w=phase*oriented orientation (radial ‖w‖ s)

theorem angularChoice_nonempty {N : ℕ} (hn : 0<N) (w : ℂ) : Nonempty (AngularChoice N w) := by
  obtain ⟨k,s,p,u,pow,how⟩ := fold_into_sector hn w
  rcases how with e|e
  · exact ⟨⟨s,⟨p,u⟩,_,pow,false,e⟩⟩
  · exact ⟨⟨s,⟨p,u⟩,_,pow,true,e⟩⟩

def foldedInverse {N : ℕ} (hn : 0<N) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  let d := (angularChoice_nonempty hn w).some
  d.phase * oriented d.orientation (f (radial ‖w‖ d.s))

theorem foldedInverse_value {N : ℕ} (hn : 0<N) {w : ℂ} (nz : w≠0) (f : ℂ → ℂ)
    (real_edges : ∀ t, t=0 ∨ t=polygonAngle N → conj (f (radial ‖w‖ t)/radial ‖w‖ t) =
      f (radial ‖w‖ t)/radial ‖w‖ t) (c : AngularChoice N w) :
    foldedInverse hn f w = c.phase*oriented c.orientation (f (radial ‖w‖ c.s)) := by
  let d := (angularChoice_nonempty hn w).some
  have same := overlap_angles hn (norm_pos_iff.mpr nz) d.in_range c.in_range d.root c.root
    (d.represents.symm.trans c.represents)
  let v := radial ‖w‖ c.s
  have nv : v≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)) (Complex.exp_ne_zero _)
  have ids (k : AngularChoice N w) (e : k.s=c.s) :
      k.phase*oriented k.orientation (f (radial ‖w‖ k.s)) = w*oriented k.orientation (f v / v) := by
    have rep := k.represents
    rw [e] at rep ⊢
    change w=k.phase*oriented k.orientation v at rep
    change k.phase*oriented k.orientation (f v) = _
    calc
      _ = (k.phase*oriented k.orientation v)*oriented k.orientation (f v/v) := by
        rw [mul_assoc]
        have unit : v*(f v/v)=f v := by field_simp
        cases k.orientation <;> simp only [oriented,Bool.false_eq_true,ite_true,ite_false,← map_mul,unit]
      _ = _ := congrArg (fun t : ℂ ↦ t*oriented k.orientation (f v/v)) rep.symm
  change d.phase*oriented d.orientation _=_
  rw [ids d same.1,ids c rfl]
  by_cases parity : d.orientation=c.orientation
  · rw [parity]
  · have isReal := real_edges _ (same.1 ▸ same.2 parity)
    change conj (f v/v)=f v/v at isReal
    cases d.orientation <;> cases c.orientation <;> simp only [oriented,ite_true,ite_false,Bool.false_eq_true,isReal]

end OggCES.CDT.Schwarz

