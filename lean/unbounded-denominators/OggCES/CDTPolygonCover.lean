module
public import OggCES.CDTPolygonSymmetry

/-! Coverage of the closed fundamental polygon by the dihedral copies of
the closed Schwarz triangle, including radial seams and the center. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set Metric
open scoped ComplexConjugate

private theorem closes {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {s : Set A} {t : Set B}
    {f : A → B} (co : Continuous f) (maps : MapsTo f s t) : MapsTo f (closure s) (closure t) := by
  change closure s ⊆ f ⁻¹' closure t
  apply closure_minimal _ (isClosed_closure.preimage co)
  exact fun _ ha ↦ subset_closure (maps ha)

private theorem polar_closed_sector {N : ℕ} (h : 2≤N) {r s : ℝ} (rr : 0≤r)
    (ps : 0≤s) (us : s≤polygonAngle N) : (r:ℂ)*circlePoint (-s)∈closure (fundamentalSector N) := by
  have θp : 0<polygonAngle N := div_pos Real.pi_pos (by exact_mod_cast (show 0<N by omega))
  have rays (a : ℝ) (ap : 0<a) : (a:ℂ)*circlePoint (-s)∈closure (fundamentalSector N) := by
    apply closes (f:=fun t : ℝ ↦ (a:ℂ)*circlePoint (-t)) (s:=Ioo 0 (polygonAngle N))
      (by unfold circlePoint; fun_prop) (fun t ht ↦ sector_polar h ap ht.1 ht.2)
    rw [closure_Ioo θp.ne]
    exact ⟨ps,us⟩
  have take := closes (f:=fun a : ℝ ↦ (a:ℂ)*circlePoint (-s)) (s:=Ioi (0:ℝ))
    (t:=closure (fundamentalSector N)) (by fun_prop) (fun a ap ↦ rays a ap)
  rw [closure_Ioi,closure_closure] at take
  exact take rr

theorem sidePower_radial (c w : ℂ) (a : ℝ) :
    sidePower c ((a:ℂ)*w) = a*sidePower c w + (1-a)*(1-a*normSq w) := by
  simp only [side_power_formula,map_mul,normSq_ofReal,conj_ofReal]
  have id : c*((a:ℂ)*conj w)=(a:ℂ)*(c*conj w) := by ring
  rw [id,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  ring

theorem polar_triangle_closure {N : ℕ} (h : 2≤N) {r s : ℝ} (rr : 0≤r) (sm : r<1)
    (ps : 0≤s) (us : s≤polygonAngle N) (ok : 0≤sidePower (firstCenter N h) ((r:ℂ)*circlePoint (-s))) :
    (r:ℂ)*circlePoint (-s)∈closure (openTriangle N) := by
  let w := (r:ℂ)*circlePoint (-s)
  have wn : ‖w‖=r := by simp only [w,norm_mul,norm_circlePoint,mul_one,Complex.norm_of_nonneg rr]
  let T := ball (0:ℂ) 1 ∩ {u : ℂ | 0<sidePower (firstCenter N h) u}
  have op : IsOpen T := isOpen_ball.inter (isOpen_lt continuous_const (by unfold sidePower; fun_prop))
  have realize : T ∩ fundamentalSector N ⊆ openTriangle N := fun _ a ↦
    sector_in_triangle h a.2 (mem_ball_zero_iff.mp a.1.1) a.1.2
  have incl (a : ℝ) (pa : 0<a) (sa : a<1) : (a:ℂ)*w ∈ closure (openTriangle N) := by
    apply closure_mono realize
    apply op.inter_closure
    have normw : normSq w<1 := by rw [normSq_eq_norm_sq,wn]; nlinarith
    have small : a*normSq w<1 := by nlinarith [mul_pos pa (sub_pos.mpr normw)]
    refine ⟨⟨mem_ball_zero_iff.mpr ?_,?_⟩,?_⟩
    · rw [norm_mul,Complex.norm_of_nonneg pa.le,wn]
      nlinarith [mul_pos pa (sub_pos.mpr sm)]
    · change 0<sidePower (firstCenter N h) ((a:ℂ)*w)
      rw [sidePower_radial]
      exact add_pos_of_nonneg_of_pos (mul_nonneg pa.le ok) (mul_pos (sub_pos.mpr sa) (sub_pos.mpr small))
    · change (a:ℂ)*((r:ℂ)*circlePoint (-s))∈_
      rw [← mul_assoc,← ofReal_mul]
      exact polar_closed_sector h (mul_nonneg pa.le rr) ps us
  have extend := closes (f:=fun a : ℝ ↦ (a:ℂ)*w) (s:=Ioo (0:ℝ) 1) (t:=closure (openTriangle N))
    (by fun_prop) (fun a ha ↦ incl a ha.1 ha.2)
  rw [closure_Ioo zero_ne_one,closure_closure] at extend
  simpa only [ofReal_one,one_mul] using extend (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

theorem core_triangle_cover {N : ℕ} (h : 2≤N) {w : ℂ} (sm : ‖w‖<1)
    (hw : (regularMirrors (2*N) (by omega)).Core w) :
    ∃ (k : ℤ) (v : ℂ), v∈closure (openTriangle N) ∧ ‖v‖=‖w‖ ∧
      let ζ := circlePoint (2*(k:ℝ)*polygonAngle N)
      ζ^N=1 ∧ (w=ζ*v ∨ w=ζ*conj v) := by
  obtain ⟨k,s,ps,us,unit,how⟩ := fold_into_sector (show 0<N by omega) w
  let v := (‖w‖:ℂ)*circlePoint (-s)
  let ζ := circlePoint (2*(k:ℝ)*polygonAngle N)
  have turn : ζ=vertexTurn (2*N) (2*k) := by
    unfold ζ vertexTurn; congr 1
    unfold polygonAngle
    have nn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
    push_cast; field_simp
  have vt : (regularMirrors (2*N) (by omega)).Core v := by
    change w=ζ*v ∨ w=ζ*conj v at how
    rcases how with e|e <;> rw [e,turn] at hw
    · exact (core_rotate _ _ _).mp hw
    · exact (core_conj _ _).mp ((core_rotate _ _ _).mp hw)
  refine ⟨k,v,polar_triangle_closure h (norm_nonneg _) sm ps us (le_of_not_gt (vt ⟨0,by omega⟩)),?_,unit,how⟩
  simp only [v,norm_mul,norm_circlePoint,mul_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg w)]

end OggCES.CDT.Schwarz

