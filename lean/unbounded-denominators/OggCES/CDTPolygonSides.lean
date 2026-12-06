module
public import OggCES.CDTPolygonInverseCharts
public import OggCES.CDTSchwarzArcInverse

/-! Identification of all sides with rotations or conjugates of side zero
and transport of its actual reflection. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set Function
open scoped ComplexConjugate

theorem angular_power {a : ℂ} (ha : ‖a‖=1) (b : Bool) (c w : ℂ) :
    sidePower (angularMap a b c) (angularMap a b w)=sidePower c w := by
  cases b
  · exact sidePower_rot ha _ _
  · exact (sidePower_rot ha _ _).trans (sidePower_conj _ _)

private theorem reflect_rotate {a : ℂ} (ha : ‖a‖=1) (c w : ℂ) :
    sideReflection (a*c) (a*w)=a*sideReflection c w := by
  have sq : normSq a=1 := by rw [normSq_eq_norm_sq,ha,one_pow]
  have inv : (conj a)⁻¹=a := by rw [← inv_eq_conj ha,inv_inv]
  simp only [sideReflection,← mul_sub,map_mul,sq,one_mul,div_eq_mul_inv,mul_inv_rev,inv]; ring

private theorem reflect_conj (c w : ℂ) : sideReflection (conj c) (conj w)=conj (sideReflection c w) := by
  simp only [sideReflection,normSq_conj,← map_sub,map_add,map_div₀,conj_ofReal]

theorem angular_reflect {a : ℂ} (ha : ‖a‖=1) (b : Bool) (c w : ℂ) :
    sideReflection (angularMap a b c) (angularMap a b w)=angularMap a b (sideReflection c w) := by
  cases b
  · exact reflect_rotate ha _ _
  · exact (reflect_rotate ha _ _).trans (congrArg (a*·) (reflect_conj _ _))

theorem angular_flip {a : ℂ} (ha : ‖a‖=1) (b : Bool) (w : ℂ) :
    angularMap a b (conj w)=a^2*conj (angularMap a b w) := by
  have one : a*conj a=1 := by rw [mul_conj,normSq_eq_norm_sq,ha,one_pow,ofReal_one]
  have h (v : ℂ) : a^2*(conj a*v)=a*v := by
    calc
      _ = a*((a*conj a)*v) := by ring
      _ = a*v := by rw [one,one_mul]
  cases b <;> simp only [angularMap,oriented,ite_true,ite_false,Bool.false_eq_true,map_mul,
    starRingEnd_self_apply,h]

private theorem double_turn {N : ℕ} (h : 2≤N) (k : ℤ) :
    vertexTurn N k=vertexTurn (2*N) (2*k) := by
  unfold vertexTurn; congr 1
  unfold polygonAngle
  have np : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  push_cast; field_simp

theorem side_index_exists {N : ℕ} (h : 2≤N) (j : Fin (2*N)) :
    ∃ i : SectorIndex N, regularCenter (2*N) j=angularMap (sectorPhase i) i.2 (firstCenter N h) := by
  let m := 2*N
  let l : ℤ := -((((j:ℕ):ℤ)+1)/2)
  obtain ⟨a,ha⟩ := finite_vertex (show 0<N by omega) l
  have first : firstCenter N h=sideCenter m 0 := (sideCenter_fin m (⟨0,by dsimp [m]; omega⟩)).symm
  by_cases even : (j:ℕ)%2=0
  · refine ⟨(a,false),?_⟩
    change regularCenter m j=vertexTurn N (a:ℕ)*firstCenter N h
    rw [ha,double_turn h,first,← sideCenter_fin]
    have idx : ((j:ℕ):ℤ)+2*l=0 := by dsimp [l]; omega
    exact (idx ▸ sideCenter_rotate m ((j:ℕ):ℤ) (2*l)).symm
  · refine ⟨(a,true),?_⟩
    change regularCenter m j=vertexTurn N (a:ℕ)*conj (firstCenter N h)
    rw [ha,double_turn h,first,sideCenter_conj,← sideCenter_fin]
    have idx : ((j:ℕ):ℤ)+2*l= -(0:ℤ)-1 := by dsimp [l]; omega
    exact (idx ▸ sideCenter_rotate m ((j:ℕ):ℤ) (2*l)).symm

def sideIndex {N : ℕ} (h : 2≤N) (j : Fin (2*N)) := (side_index_exists h j).choose
theorem sideIndex_center {N : ℕ} (h : 2≤N) (j : Fin (2*N)) :
    regularCenter (2*N) j=angularMap (sectorPhase (sideIndex h j)) (sideIndex h j).2 (firstCenter N h) :=
  (side_index_exists h j).choose_spec

private theorem first_low {N : ℕ} (h : 2≤N) {z : ℂ} (sm : ‖z‖<1) (edge : sidePower (firstCenter N h) z=0) :
    z.im<0 := by
  obtain ⟨t,nt,c,_⟩ := firstCenter_parameters h
  have power : sidePower (firstCenter N h) z=normSq (1-z)-2*t*z.im := by
    rw [c]; simp [sidePower,normSq_apply]; ring
  have nz : 1-z≠0 := by intro e; rw [← sub_eq_zero.mp e,norm_one] at sm; exact lt_irrefl _ sm
  have pos := normSq_pos.mpr nz
  rw [power] at edge
  by_contra! opposite
  nlinarith [mul_nonpos_of_nonpos_of_nonneg nt.le opposite]

theorem first_side_sector {N : ℕ} (h : 2≤N) {z : ℂ} (sm : ‖z‖<1) (edge : sidePower (firstCenter N h) z=0) :
    z∈fundamentalSector N := by
  let a := circlePoint (-polygonAngle N)
  have unit : ‖a‖=1 := norm_circlePoint _
  have first : a*conj (firstCenter N h)=firstCenter N h := by
    unfold firstCenter regularCenter
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul,map_div₀,conj_ofReal,circlePoint_conj,neg_neg]
    rw [mul_div_assoc',← circlePoint_add]
    congr 2
    unfold polygonAngle
    have np : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
    push_cast; field_simp; norm_num
  have image := (sidePower_rot unit (conj (firstCenter N h)) (conj z)).trans ((sidePower_conj _ _).trans edge)
  rw [first] at image
  have neg := first_low h (z:=a*conj z) (by rwa [norm_mul,unit,one_mul,norm_conj]) image
  refine ⟨first_low h sm edge,?_⟩
  change 0<(z*circlePoint (polygonAngle N)).im
  have flip : a*conj z=conj (z*circlePoint (polygonAngle N)) := by rw [map_mul,circlePoint_conj,mul_comm]
  rwa [flip,conj_im,neg_lt_zero] at neg

theorem sector_polar_repr {N : ℕ} (h : 2≤N) {z : ℂ} (hz : z∈fundamentalSector N) :
    ∃ s∈Ioo 0 (polygonAngle N), z=radial ‖z‖ s := by
  let θ := polygonAngle N
  have np : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have p : 0<θ := div_pos Real.pi_pos (zero_lt_one.trans np)
  have q : θ<Real.pi := div_lt_self Real.pi_pos np
  have low := arg_neg_iff.mpr hz.1
  have nz : z≠0 := fun e ↦ (not_lt_of_ge (by simp [e])) (show z.im<0 from hz.1)
  have positive : 0<(z*circlePoint θ).im := hz.2
  have ap := lt_of_le_of_ne (arg_nonneg_iff.mpr positive.le) (fun e ↦ positive.ne' (arg_eq_zero_iff.mp e.symm).2)
  have rot : (circlePoint θ).arg=θ := by
    rw [circlePoint,arg_exp_mul_I,toIocMod_eq_self]; exact ⟨by linarith [Real.pi_pos],by linarith⟩
  have bet : z.arg+(circlePoint θ).arg∈Ioc (-Real.pi) Real.pi := by
    rw [rot]; constructor <;> linarith [neg_pi_lt_arg z]
  have nu : circlePoint θ≠0 := Complex.exp_ne_zero _
  rw [arg_mul nz nu bet,rot] at ap
  refine ⟨-z.arg,⟨neg_pos.mpr low,by linarith⟩,?_⟩
  simpa only [radial,neg_neg,circlePoint] using (norm_mul_exp_arg_mul_I z).symm

end OggCES.CDT.Schwarz

