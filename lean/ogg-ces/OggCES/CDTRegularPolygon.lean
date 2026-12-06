import OggCES.CDTGeodesicMirrors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The geodesic reflection system of the regular ideal polygon with its
vertices at the m-th roots of unity. Side zero borders the lower sector. -/

section
noncomputable section
namespace OggCES.CDT.Schwarz
open Complex

def polygonAngle (m : ℕ) := Real.pi/(m:ℝ)

def circlePoint (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

def regularCenter (m : ℕ) (i : Fin m) : ℂ :=
  circlePoint (-((2*(i:ℕ)+1:ℝ)*polygonAngle m)) / (Real.cos (polygonAngle m):ℂ)

theorem angle_bounds {m : ℕ} (hm : 3 ≤ m) :
    0<polygonAngle m ∧ polygonAngle m<Real.pi/2 ∧ (m:ℝ)*polygonAngle m=Real.pi := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨div_pos Real.pi_pos mp,?_,?_⟩
  · unfold polygonAngle
    rw [div_lt_div_iff₀ mp (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_pos,show (2:ℝ) < m by exact_mod_cast (show 2 < m by omega)]
  · unfold polygonAngle; field_simp

theorem angle_cos {m : ℕ} (hm : 3 ≤ m) : 0<Real.cos (polygonAngle m) ∧ Real.cos (polygonAngle m)<1 := by
  obtain ⟨p,h,_⟩ := angle_bounds hm
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h⟩,?_⟩
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x:=0) (y:=polygonAngle m) le_rfl (by linarith [Real.pi_pos]) p

@[simp] theorem norm_circlePoint (a : ℝ) : ‖circlePoint a‖=1 := Complex.norm_exp_ofReal_mul_I a

theorem circlePoint_add (a b : ℝ) : circlePoint (a+b)=circlePoint a*circlePoint b := by
  simp only [circlePoint,ofReal_add,add_mul,Complex.exp_add]

private theorem chord_sum (a b : ℝ) :
    ‖circlePoint a+circlePoint b‖=2*|Real.cos ((a-b)/2)| := by
  let v := (a+b)/2
  let u := (a-b)/2
  have id : circlePoint a+circlePoint b=circlePoint v*(circlePoint u+circlePoint (-u)) := by
    rw [mul_add,← circlePoint_add,← circlePoint_add]
    congr 2 <;> dsimp [u,v] <;> ring
  have sm : circlePoint u+circlePoint (-u)=2*(Real.cos u:ℂ) := by
    simpa only [circlePoint,Complex.ofReal_neg,Complex.ofReal_cos] using (Complex.two_cos (u:ℂ)).symm
  rw [id,sm,norm_mul,norm_circlePoint,one_mul,norm_mul]
  rw [Complex.norm_real,Real.norm_eq_abs]; norm_num; rfl

theorem regularCenter_outside {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : 1<‖regularCenter m i‖ := by
  obtain ⟨p,h⟩ := angle_cos hm
  rw [regularCenter,norm_div,norm_circlePoint,Complex.norm_of_nonneg p.le]
  exact (one_lt_div p).mpr (by simpa using h)

private theorem center_pair_lt {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} (lt : i<j) :
    ‖regularCenter m i+regularCenter m j‖ ≤ 2 := by
  let θ := polygonAngle m
  obtain ⟨p,_,prod⟩ := angle_bounds hm
  have pos := (angle_cos hm).1
  let t := ((j:ℕ)-(i:ℕ):ℝ)*θ
  have low : θ ≤ t := by
    have gap : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    dsimp [t]; nlinarith
  have hi : t ≤ Real.pi-θ := by
    have small : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show j.val+1 ≤ m from j.isLt)
    have nn : 0 ≤ (i:ℝ) := by positivity
    change (m:ℝ)*θ=Real.pi at prod
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-(j:ℝ)-1 by linarith) (show 0 ≤ θ from p.le),
      mul_nonneg nn (show 0 ≤ θ from p.le)]
  have absCos : |Real.cos t| ≤ Real.cos θ := by
    apply abs_le.mpr
    constructor
    · have h := Real.cos_le_cos_of_nonneg_of_le_pi (x:=t) (y:=Real.pi-θ) (p.le.trans low) (by linarith) hi
      rw [Real.cos_pi_sub] at h; linarith
    · exact Real.cos_le_cos_of_nonneg_of_le_pi p.le (by linarith) low
  have mid : (-((2*(i:ℕ)+1:ℝ)*θ)-(-((2*(j:ℕ)+1:ℝ)*θ)))/2=t := by dsimp [t]; ring
  change ‖circlePoint (-((2*(i:ℕ)+1:ℝ)*θ))/(Real.cos θ:ℂ)+
    circlePoint (-((2*(j:ℕ)+1:ℝ)*θ))/(Real.cos θ:ℂ)‖ ≤ 2
  rw [← add_div,norm_div,chord_sum,mid,Complex.norm_of_nonneg pos.le]
  apply (div_le_iff₀ pos).mpr
  exact mul_le_mul_of_nonneg_left absCos (by norm_num)

theorem regularCenter_pair {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) (ij : i≠j) :
    ‖regularCenter m i+regularCenter m j‖ ≤ 2 := by
  rcases lt_or_gt_of_ne ij with h|h
  · exact center_pair_lt hm h
  · rw [add_comm]; exact center_pair_lt hm h

def regularMirrors (m : ℕ) (hm : 3 ≤ m) : DiskMirrors (Fin m) :=
  geodesicMirrors (regularCenter m) (regularCenter_outside hm) (regularCenter_pair hm)

theorem regular_polygon_reflection {N : ℕ} (h : 2 ≤ N) {z : ℂ} (hz : ‖z‖<1) :
    ∃ w : ℂ, Relation.ReflTransGen (regularMirrors (2*N) (by omega)).Step z w ∧
      ‖w‖ ≤ ‖z‖ ∧ ∀ i, 0 ≤ sidePower (regularCenter (2*N) i) w := by
  obtain ⟨w,path,leq,done⟩ := (regularMirrors (2*N) (by omega)).terminates hz
  exact ⟨w,path,leq,fun i ↦ le_of_not_gt (done i)⟩

end OggCES.CDT.Schwarz
