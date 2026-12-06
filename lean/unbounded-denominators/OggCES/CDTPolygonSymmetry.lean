module
public import OggCES.CDTPolygonSectors
public import OggCES.CDTMirrorExtension

/-! Angular symmetries of the genuine central polygon and strict interior
membership along radii ending at its ideal vertices. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex Set Function
open scoped ComplexConjugate

def sideCenter (m : ℕ) (j : ℤ) : ℂ :=
  circlePoint (-((2*(j:ℝ)+1)*polygonAngle m))/(Real.cos (polygonAngle m):ℂ)

def vertexTurn (m : ℕ) (j : ℤ) := circlePoint (2*(j:ℝ)*polygonAngle m)

theorem sideCenter_fin (m : ℕ) (i : Fin m) : sideCenter m (i:ℕ)=regularCenter m i := by
  simp only [sideCenter,regularCenter,Int.cast_natCast]

theorem sideCenter_period {m : ℕ} (hm : 3≤m) : Periodic (sideCenter m) (m:ℤ) := by
  intro j
  let θ := polygonAngle m
  obtain ⟨_,_,prod⟩ := angle_bounds hm
  have angle : -((2*((j+(m:ℤ):ℤ):ℝ)+1)*θ)=-(2*(j:ℝ)+1)*θ+(-(2*Real.pi)) := by
    push_cast
    change (m:ℝ)*θ=Real.pi at prod
    linarith
  have turn : circlePoint (-(2*Real.pi))=1 := by
    simp only [circlePoint,ofReal_neg,ofReal_mul,ofReal_ofNat,neg_mul,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one]
  unfold sideCenter
  change circlePoint (-((2*((j+(m:ℤ):ℤ):ℝ)+1)*θ))/_= _
  rw [angle,circlePoint_add,turn,mul_one,neg_mul]

theorem sideCenter_index {m : ℕ} (hm : 3≤m) (j : ℤ) :
    ∃ i : Fin m, regularCenter m i=sideCenter m j := by
  have mp : (0:ℤ)<m := by exact_mod_cast (show 0<m by omega)
  let b := j%(m:ℤ)
  have bp : 0≤b := Int.emod_nonneg j mp.ne'
  have bl : b<m := Int.emod_lt_of_pos j mp
  let i : Fin m := ⟨b.toNat,by omega⟩
  refine ⟨i,?_⟩
  rw [← sideCenter_fin,show ((i:ℕ):ℤ)=b by dsimp [i]; omega]
  have same := ((sideCenter_period hm).int_mul (j/(m:ℤ))) b
  have val : b+(j/(m:ℤ))*(m:ℤ)=j := by rw [mul_comm]; exact Int.emod_add_mul_ediv .. 
  simpa only [Int.cast_id,val] using same.symm

theorem sideCenter_rotate (m : ℕ) (i k : ℤ) : vertexTurn m k*sideCenter m (i+k)=sideCenter m i := by
  simp only [vertexTurn,sideCenter,mul_div_assoc',← circlePoint_add]
  congr 2
  push_cast
  ring

theorem sideCenter_conj (m : ℕ) (i : ℤ) : conj (sideCenter m i)=sideCenter m (-i-1) := by
  simp only [sideCenter,map_div₀,conj_ofReal,circlePoint_conj]
  congr 2
  push_cast
  ring

theorem sidePower_rot {a : ℂ} (ha : ‖a‖=1) (c z : ℂ) : sidePower (a*c) (a*z)=sidePower c z := by
  have sq : normSq a=1 := by rw [normSq_eq_norm_sq,ha,one_pow]
  simp only [sidePower,← mul_sub,map_mul,sq,one_mul]

theorem sidePower_conj (c z : ℂ) : sidePower (conj c) (conj z)=sidePower c z := by
  simp only [sidePower,← map_sub,normSq_conj]

theorem core_iff_all_sides {m : ℕ} (hm : 3≤m) (z : ℂ) :
    (regularMirrors m hm).Core z ↔ ∀ i : ℤ, 0≤sidePower (sideCenter m i) z := by
  constructor
  · intro h j
    obtain ⟨i,eqn⟩ := sideCenter_index hm j
    exact eqn ▸ le_of_not_gt (h i)
  · intro h i
    exact not_lt_of_ge (sideCenter_fin m i ▸ h (i:ℕ))

theorem core_rotate {m : ℕ} (hm : 3≤m) (k : ℤ) (z : ℂ) :
    (regularMirrors m hm).Core (vertexTurn m k*z) ↔ (regularMirrors m hm).Core z := by
  simp only [core_iff_all_sides]
  have sym (j : ℤ) : sidePower (sideCenter m j) (vertexTurn m k*z)=sidePower (sideCenter m (j+k)) z := by
    conv_lhs => rw [← sideCenter_rotate m j k]
    exact sidePower_rot (norm_circlePoint _) _ _
  simp only [sym]
  exact ⟨fun h i ↦ by simpa using h (i-k),fun h i ↦ h _⟩

theorem core_conj {m : ℕ} (hm : 3≤m) (z : ℂ) :
    (regularMirrors m hm).Core (conj z) ↔ (regularMirrors m hm).Core z := by
  simp only [core_iff_all_sides]
  have sym (j : ℤ) : sidePower (sideCenter m (-j-1)) (conj z)=sidePower (sideCenter m j) z :=
    sideCenter_conj m j ▸ sidePower_conj _ _
  constructor
  · intro h j; rw [← sym]; exact h _
  · intro h j
    have e := sym (-j-1)
    rw [show -(-j-1)-1=j by ring] at e
    rw [e]
    exact h _

theorem sideCenter_real_le {N : ℕ} (h : 2≤N) (i : Fin (2*N)) : (regularCenter (2*N) i).re≤1 := by
  let m := 2*N
  let j : Fin m := ⟨m-1-i.val,by dsimp [m]; omega⟩
  have ne : i≠j := by
    intro e
    have := congrArg Fin.val e
    change i.val=2*N-1-i.val at this
    omega
  have conjc : regularCenter m j=conj (regularCenter m i) := by
    rw [← sideCenter_fin,← sideCenter_fin,sideCenter_conj]
    have val : ((j:ℕ):ℤ) = -((i:ℕ):ℤ)-1+(m:ℤ) := by dsimp [j,m]; omega
    rw [val]
    exact sideCenter_period (show 3≤m by dsimp [m]; omega) _
  have apart := regularCenter_pair (show 3≤m by dsimp [m]; omega) i j ne
  rw [conjc,Complex.add_conj] at apart
  rw [norm_real,Real.norm_eq_abs] at apart
  linarith [(le_abs_self (2*(regularCenter m i).re)).trans apart]

theorem radius_strict {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0≤r) (sr : r<1) (i : Fin (2*N)) :
    0<sidePower (regularCenter (2*N) i) (r:ℂ) := by
  rw [side_power_formula]
  simp only [normSq_ofReal,conj_ofReal,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_right (sideCenter_real_le h i) hr,sq_pos_of_pos (sub_pos.mpr sr)]


theorem rotated_radius_strict {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0≤r) (sr : r<1)
    (k : ℤ) (i : Fin (2*N)) : 0<sidePower (regularCenter (2*N) i) (vertexTurn (2*N) k*(r:ℂ)) := by
  let m := 2*N
  let l := ((i:ℕ):ℤ)+k
  obtain ⟨j,eqn⟩ := sideCenter_index (show 3≤m by dsimp [m]; omega) l
  rw [← sideCenter_fin,← sideCenter_rotate (2*N) ((i:ℕ):ℤ) k,
    sidePower_rot (a:=vertexTurn (2*N) k) (norm_circlePoint _) (sideCenter (2*N) (((i:ℕ):ℤ)+k)) (r:ℂ)]
  exact eqn ▸ radius_strict h hr sr j

theorem opposite_radius_strict {N : ℕ} (h : 2≤N) {r : ℝ} (hr : 0≤r) (sr : r<1) :
    0<sidePower (firstCenter N h) (circlePoint (-polygonAngle N)*(r:ℂ)) := by
  have turn : circlePoint (-polygonAngle N)=vertexTurn (2*N) (-1) := by
    unfold vertexTurn; congr 1
    unfold polygonAngle
    have nn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
    push_cast; field_simp
  rw [turn]
  exact rotated_radius_strict h hr sr (-1) ⟨0,by omega⟩

end OggCES.CDT.Schwarz

