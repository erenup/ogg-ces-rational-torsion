module
public import OggCES.CDTSchwarzTriangle
/-! Convex coordinates for the fundamental triangle and uniqueness of its analytic boundary germs. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Filter Metric
open scoped Topology

def klein (z : ℂ) : ℂ := ((2/(1+‖z‖^2):ℝ):ℂ)*z
def poincare (u : ℂ) : ℂ := ((1/(1+Real.sqrt (1-‖u‖^2)):ℝ):ℂ)*u

theorem klein_continuous : Continuous klein := by unfold klein;fun_prop (disch := intro x;positivity)
theorem poincare_continuous : Continuous poincare := by unfold poincare;fun_prop (disch := intro x;positivity)

private theorem klein_norm (z : ℂ) : ‖klein z‖=2*‖z‖/(1+‖z‖^2) := by
  rw [klein,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  ring

theorem klein_norm_lt {z : ℂ} (hz : ‖z‖<1) : ‖klein z‖<1 := by
  rw [klein_norm,div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz)]

theorem poincare_klein {z : ℂ} (hz : ‖z‖<1) : poincare (klein z)=z := by
  let r := ‖z‖
  have pr : 0<1+r^2 := by positivity
  have sr : r^2<1 := by change ‖z‖^2<1;nlinarith [norm_nonneg z]
  have e : Real.sqrt (1-‖klein z‖^2)=(1-r^2)/(1+r^2) := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (sub_pos.mpr sr) pr)).mpr
    rw [klein_norm];change _=1-(2*r/(1+r^2))^2
    field_simp;ring
  rw [poincare,e,klein,←mul_assoc,←Complex.ofReal_mul]
  suffices (1/(1+(1-r^2)/(1+r^2)))*(2/(1+r^2))=1 by rw [this,Complex.ofReal_one,one_mul]
  field_simp
  ring

theorem klein_poincare {u : ℂ} (hu : ‖u‖<1) : klein (poincare u)=u ∧ ‖poincare u‖<1 := by
  let s := Real.sqrt (1-‖u‖^2)
  have nn : 0≤1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have ss : 0≤s := Real.sqrt_nonneg _
  have ps : 0<1+s := by linarith
  have es : s^2=1-‖u‖^2 := Real.sq_sqrt nn
  have nm : ‖poincare u‖ = ‖u‖/(1+s) := by
    rw [poincare,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    change 1/(1+s)*_=_
    ring
  refine ⟨?_,by rw [nm,div_lt_one ps];linarith⟩
  rw [klein,nm,poincare,←mul_assoc,←Complex.ofReal_mul]
  suffices 2/(1+(‖u‖/(1+s))^2)*(1/(1+s))=1 by rw [this,Complex.ofReal_one,one_mul]
  field_simp
  nlinarith

def kleinTriangle (N : ℕ) : Set ℂ :=
  fundamentalSector N ∩ ball 0 1 ∩ {u | sideHeight N < u.im+sideHeight N*u.re}

theorem kleinTriangle_convex (N : ℕ) : Convex ℝ (kleinTriangle N) := by
  apply ((sector_convex N).inter (convex_ball 0 1)).inter
  apply convex_halfSpace_gt _ _
  constructor
  · intro u v
    simp only [Complex.add_re,Complex.add_im];ring
  · intro r u
    simp only [Complex.real_smul,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero,smul_eq_mul];ring

theorem mem_kleinTriangle_iff {N : ℕ} {z : ℂ} (hz : ‖z‖<1) :
    klein z∈kleinTriangle N ↔ z∈openTriangle N := by
  let c := sideHeight N
  let t := 2/(1+‖z‖^2)
  have ht : 0<t := by dsimp [t];positivity
  have ht' : 0<1+‖z‖^2 := by positivity
  have ms : klein z∈fundamentalSector N ↔ z∈fundamentalSector N := by
    refine ⟨fun k ↦ ?_,fun k ↦ sector_rescale k ht⟩
    have u := sector_rescale k (inv_pos.mpr ht)
    rwa [klein,←mul_assoc,←Complex.ofReal_mul,show t⁻¹*(2/(1+‖z‖^2))=1 from inv_mul_cancel₀ ht.ne',Complex.ofReal_one,one_mul] at u
  have scale : (klein z).im+c*(klein z).re=t*(z.im+c*z.re) := by change ((t:ℂ)*z).im+c*((t:ℂ)*z).re=_;simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero];ring
  have eqn : Complex.normSq (1-z)=1+‖z‖^2-2*z.re := by
    rw [Complex.sq_norm];simp [Complex.normSq_apply];ring
  have cmp : c<(klein z).im+c*(klein z).re ↔ c*Complex.normSq (1-z)<2*z.im := by
    rw [scale,eqn,show t*(z.im+c*z.re)=2*(z.im+c*z.re)/(1+‖z‖^2) by dsimp [t];ring,lt_div_iff₀ ht']
    constructor <;> intro hh <;> nlinarith
  change ((klein z∈fundamentalSector N ∧ klein z∈ball 0 1) ∧ _) ↔ _ ∧ _ ∧ _
  rw [ms,cayley_height_iff hz,←cmp]
  simp [klein_norm_lt hz,hz,c]

/-- The open triangle meets arbitrarily small neighborhoods of each
point of the disk in a preconnected set, including at geodesic seams. -/
theorem triangle_connected_basis {N : ℕ} {w : ℂ} (hw : ‖w‖<1) {U : Set ℂ} (hU : U∈𝓝 w) :
    ∃ V : Set ℂ, IsOpen V ∧ w∈V ∧ V⊆U ∧ IsPreconnected (V∩openTriangle N) := by
  have near : poincare ⁻¹' U∈𝓝 (klein w) := by
    apply poincare_continuous.continuousAt.preimage_mem_nhds
    simpa only [poincare_klein hw] using hU
  obtain ⟨r,pr,inc⟩ := Metric.mem_nhds_iff.mp near
  let B := ball (klein w) r
  let V := ball (0:ℂ) 1 ∩ klein ⁻¹' B
  have cv : Convex ℝ (B∩kleinTriangle N) := (convex_ball _ _).inter (kleinTriangle_convex N)
  have eqn : V∩openTriangle N = poincare '' (B∩kleinTriangle N) := by
    ext z
    constructor
    · rintro ⟨⟨small,inside⟩,tri⟩
      have sz := mem_ball_zero_iff.mp small
      exact ⟨klein z,⟨inside,(mem_kleinTriangle_iff sz).mpr tri⟩,poincare_klein sz⟩
    · rintro ⟨u,⟨inside,tri⟩,rfl⟩
      have sz := mem_ball_zero_iff.mp tri.1.2
      have e := klein_poincare sz
      refine ⟨⟨mem_ball_zero_iff.mpr e.2,show klein (poincare u)∈B by rwa [e.1]⟩,(mem_kleinTriangle_iff e.2).mp ?_⟩
      rwa [e.1]
  refine ⟨V,isOpen_ball.inter (klein_continuous.isOpen_preimage B isOpen_ball),⟨mem_ball_zero_iff.mpr hw,mem_ball_self pr⟩,?_,?_⟩
  · intro z hz
    have hm := inc hz.2
    change poincare (klein z)∈U at hm
    rwa [poincare_klein (mem_ball_zero_iff.mp hz.1)] at hm
  · rw [eqn]
    exact cv.isPreconnected.image _ poincare_continuous.continuousOn

/-- A local holomorphic inverse selected by points approaching a geodesic
boundary agrees with the unique interior inverse on the full interior germ. -/
theorem boundary_germ_agreement {N : ℕ} (h : 2≤N) {w : ℂ} (hw : ‖w‖<1) {F : ℂ→ℂ}
    (an : AnalyticAt ℂ F w) (meet : ∃ᶠ t in 𝓝 w, t∈openTriangle N ∧ F=ᶠ[𝓝 t] triangleInverse N) :
    F =ᶠ[𝓝[openTriangle N] w] triangleInverse N := by
  obtain ⟨V,op,wv,inc,pc⟩ := triangle_connected_basis (N:=N) hw (an.eventually_analyticAt)
  obtain ⟨v,⟨vtri,same⟩,vin⟩ := (meet.and_eventually (show ∀ᶠ t in 𝓝 w,t∈V from op.mem_nhds wv)).exists
  have A : AnalyticOnNhd ℂ F (V∩openTriangle N) := fun _ ht ↦ inc ht.1
  have B : AnalyticOnNhd ℂ (triangleInverse N) (V∩openTriangle N) := fun t ht ↦
    triangleInverse_analytic h t (triangle_surjective h ht.2)
  have id := A.eqOn_of_preconnected_of_eventuallyEq B pc (show v∈V∩openTriangle N from ⟨vin,vtri⟩) same
  filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds wv),self_mem_nhdsWithin] with t v tmem
  exact id ⟨v,tmem⟩

end OggCES.CDT.Schwarz
