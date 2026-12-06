module
public import OggCES.CDTRegularSchwarzBank
public import OggCES.CDTSchwarzTriangle

/-! Polar sectors of the regular polygon and identification of the true
Schwarz triangle with the disk cut out by its first orthogonal circle. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set
open scoped ComplexConjugate

theorem circlePoint_conj (a : ℝ) : conj (circlePoint a)=circlePoint (-a) := by
  rw [circlePoint,circlePoint,← Complex.exp_conj,map_mul,conj_ofReal,conj_I,ofReal_neg]
  ring_nf

theorem circlePoint_full_turn {N : ℕ} (hn : 0<N) (k : ℤ) :
    circlePoint (2*(k:ℝ)*polygonAngle N)^N=1 := by
  unfold circlePoint polygonAngle
  rw [← Complex.exp_natCast_mul]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  have nc : (N:ℂ)≠0 := by exact_mod_cast hn.ne'
  field_simp

/-- Every point rotates, possibly after conjugation, into the closed sector
between 1 and exp(−πi/N). Rotations used here are actual N-th roots of unity. -/
theorem fold_into_sector {N : ℕ} (hn : 0<N) (w : ℂ) :
    ∃ (k : ℤ) (s : ℝ), 0≤s ∧ s≤polygonAngle N ∧
      let ζ := circlePoint (2*(k:ℝ)*polygonAngle N)
      let b := (‖w‖:ℂ)*circlePoint (-s)
      ζ^N=1 ∧ (w=ζ*b ∨ w=ζ*conj b) := by
  let θ := polygonAngle N
  have tp : 0<θ := div_pos Real.pi_pos (by exact_mod_cast hn)
  let k := ⌊(w.arg+θ)/(2*θ)⌋
  let t := w.arg-2*(k:ℝ)*θ
  have lo : -θ≤t := by
    have a := (div_lt_iff₀ (by positivity : 0<2*θ)).mp (Int.lt_floor_add_one ((w.arg+θ)/(2*θ)))
    change w.arg+θ < ((k:ℝ)+1)*(2*θ) at a
    have b := (le_div_iff₀ (by positivity : 0<2*θ)).mp (Int.floor_le ((w.arg+θ)/(2*θ)))
    change (k:ℝ)*(2*θ)≤w.arg+θ at b
    dsimp only [t]; linarith
  have hi : t≤θ := by
    have a := (div_lt_iff₀ (by positivity : 0<2*θ)).mp (Int.lt_floor_add_one ((w.arg+θ)/(2*θ)))
    change w.arg+θ < ((k:ℝ)+1)*(2*θ) at a
    dsimp only [t]; linarith
  have eqn : w=circlePoint (2*(k:ℝ)*θ)*((‖w‖:ℂ)*circlePoint t) := by
    calc
      w = (‖w‖:ℂ)*circlePoint w.arg := (norm_mul_exp_arg_mul_I _).symm
      _ = (‖w‖:ℂ)*(circlePoint (2*(k:ℝ)*θ)*circlePoint t) := by
        rw [← circlePoint_add,show 2*(k:ℝ)*θ+t=w.arg by dsimp [t]; ring]
      _ = _ := by ring
  by_cases neg : t≤0
  · exact ⟨k,-t,neg_nonneg.mpr neg,by linarith,circlePoint_full_turn hn k,Or.inl (by simpa only [neg_neg] using eqn)⟩
  · exact ⟨k,t,le_of_not_ge neg,hi,circlePoint_full_turn hn k,Or.inr (by simpa only [map_mul,conj_ofReal,
      circlePoint_conj,neg_neg] using! eqn)⟩

theorem sector_polar {N : ℕ} (h : 2≤N) {s r : ℝ} (pr : 0<r) (ps : 0<s) (lt : s<polygonAngle N) :
    (r:ℂ)*circlePoint (-s) ∈ fundamentalSector N := by
  have θp : polygonAngle N≤Real.pi := by
    unfold polygonAngle
    have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [div_le_iff₀ np]; nlinarith [Real.pi_pos,show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega)]
  have im (a : ℝ) : (circlePoint a).im=Real.sin a := by
    simp [circlePoint,Complex.exp_mul_I,Complex.sin_ofReal_re]
  constructor
  · change ((r:ℂ)*circlePoint (-s)).im<0
    simpa only [Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,im,Real.sin_neg,mul_neg,neg_lt_zero] using! mul_pos pr (Real.sin_pos_of_pos_of_lt_pi ps (lt.trans_le θp))
  · change 0<(((r:ℂ)*circlePoint (-s))*circlePoint (polygonAngle N)).im
    simp only [mul_assoc,← circlePoint_add,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,im]
    exact mul_pos pr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem cayley_side_power {N : ℕ} (h : 2≤N) {w : ℂ} (sz : ‖w‖<1) :
    0<sidePower (firstCenter N h) w ↔ sideHeight N<((1+w)/(1-w)).im := by
  obtain ⟨t,nt,c,tu⟩ := firstCenter_parameters h
  change t*sideHeight N=1 at tu
  have nw : 1-w≠0 := by intro e; rw [← sub_eq_zero.mp e,norm_one] at sz; exact lt_irrefl _ sz
  have np := normSq_pos.mpr nw
  have eqn : ((1+w)/(1-w)).im=(2*w.im)/normSq (1-w) := by
    rw [Complex.div_im]
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]; ring
  have sc : sidePower (firstCenter N h) w=normSq (1-w)-2*t*w.im := by
    rw [c]
    simp [sidePower,normSq_apply]; ring
  rw [sc,eqn,lt_div_iff₀ np]
  constructor
  · intro p
    apply lt_of_not_ge
    intro bad
    nlinarith [mul_le_mul_of_nonpos_left bad nt.le,congrArg (·*normSq (1-w)) tu]
  · intro p
    nlinarith [mul_lt_mul_of_neg_left p nt,congrArg (·*normSq (1-w)) tu]

theorem sector_in_triangle {N : ℕ} (h : 2≤N) {w : ℂ} (inside : w∈fundamentalSector N)
    (small : ‖w‖<1) (side : 0<sidePower (firstCenter N h) w) : w∈openTriangle N :=
  ⟨inside,small,(cayley_side_power h small).mp side⟩

end OggCES.CDT.Schwarz

