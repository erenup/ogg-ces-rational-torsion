module
public import OggCES.CDTRegularPolygon
public import OggCES.CDTMirrorExtension
public import OggCES.CDTSchwarzGamma
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! Global unramified disk maps from inverse branches on the regular ideal
polygon. Reflection preserves the omitted roots and the derivative at zero. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz
open Set Metric Complex Filter Function
open scoped Topology ComplexConjugate

def UnramifiedAt (f : ℂ → ℂ) (z : ℂ) := AnalyticAt ℂ f z ∧ deriv f z≠0

private theorem reflected_unramified {c z a : ℂ} (out : 1<‖c‖) (small : ‖z‖<1) (na : a≠0)
    {f : ℂ → ℂ} (reg : UnramifiedAt f (sideReflection c z)) :
    UnramifiedAt (fun w ↦ a*conj (f (sideReflection c w))) z := by
  let ρ : ℂ := (normSq c-1:ℝ)
  let G := fun w : ℂ ↦ conj c+ρ*(w-c)⁻¹
  let K := conj ∘ f ∘ conj
  have nz : z-c≠0 := sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge out.le) (e ▸ small))
  have nr : ρ≠0 := by
    have p : 0<normSq c-1 := by rw [normSq_eq_norm_sq]; nlinarith
    change ((normSq c-1:ℝ):ℂ)≠0
    exact_mod_cast p.ne'
  have Gval (w) : conj (G w)=sideReflection c w := by
    simp [G,ρ,sideReflection,div_eq_mul_inv]
  have Ghol : AnalyticAt ℂ G z := analyticAt_const.add
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv nz))
  have Gd : HasDerivAt G (0+ρ*(-(1-0)/(z-c)^2)) z := by
    exact (hasDerivAt_const _ _).add ((((hasDerivAt_id z).sub (hasDerivAt_const _ c)).inv nz).const_mul ρ)
  have Gn : 0+ρ*(-(1-0)/(z-c)^2)≠0 := by
    simp [nr,nz]
  have atf : UnramifiedAt f (conj (G z)) := Gval z ▸ reg
  have Kh : AnalyticAt ℂ K (G z) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(Complex.continuous_conj.tendsto (G z)).eventually
      (Complex.analyticAt_iff_eventually_differentiableAt.mp atf.1)] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw
  have Kd : HasDerivAt K (conj (deriv f (conj (G z)))) (G z) := by
    simpa only [starRingEnd_self_apply] using! atf.1.differentiableAt.hasDerivAt.conj_conj
  have id : (fun w ↦ a*conj (f (sideReflection c w))) = fun w ↦ a*K (G w) := by
    funext w; change _=a*conj (f (conj (G w))); rw [Gval]
  rw [id]
  refine ⟨analyticAt_const.mul (Kh.comp Ghol),?_⟩
  change deriv (fun w ↦ a*(K ∘ G) w) z≠0
  rw [((Kd.comp z Gd).const_mul a).deriv]
  exact mul_ne_zero na (mul_ne_zero ((map_ne_zero _).mpr atf.2) Gn)

private theorem regular_open {m : ℕ} (hm : 3≤m) (i : Fin m) : IsOpen ((regularMirrors m hm).active i) := by
  apply isOpen_lt _ continuous_const
  unfold sidePower
  fun_prop

private theorem regular_border {m : ℕ} (hm : 3≤m) (i : Fin m) (z : ℂ) (hz : ‖z‖<1)
    (inside : z∈(regularMirrors m hm).cap i) (edge : z∉(regularMirrors m hm).active i) :
    (regularMirrors m hm).reflect i z=z := by
  have out := regularCenter_outside hm i
  exact side_fixed (sub_ne_zero.mpr (fun e ↦ (not_lt_of_ge out.le) (e ▸ hz)))
    (le_antisymm inside (le_of_not_gt edge))

private theorem zero_core_near {m : ℕ} (hm : 3≤m) : ∀ᶠ z in 𝓝 (0:ℂ), (regularMirrors m hm).Core z := by
  apply eventually_all.mpr
  intro i
  have pos : 0<sidePower (regularCenter m i) 0 := by simp [sidePower]
  have cont : Continuous (sidePower (regularCenter m i)) := by unfold sidePower; fun_prop
  exact (cont.continuousAt.tendsto.eventually_const_lt pos).mono fun _ p ↦ p.not_gt

/-- Polygon charts for the chosen inverse suffice for the global disk map in
the degree bound. The function, its unchanged slope and avoidance of every
root of unity are conclusions. -/
theorem disk_map_of_polygon_inverse_germ {N : ℕ} (h : 2≤N) (B : ℂ → ℂ) (a : Fin (2*N) → ℂ)
    (unit : ∀ i, a i ^ N=1) (zero : B 0=0) (slope : scale N≤‖deriv B 0‖)
    (avoid : ∀ w, ‖w‖<1 → (regularMirrors (2*N) (by omega)).Core w → B w^N≠1)
    (charts : ∀ z, ‖z‖<1 → (regularMirrors (2*N) (by omega)).Core z →
      ∃ F : ℂ → ℂ, UnramifiedAt F z ∧ ∀ᶠ w in 𝓝 z,
        ((regularMirrors (2*N) (by omega)).Core w → F w=B w) ∧
        (∀ i, sidePower (regularCenter (2*N) i) w<0 →
          (regularMirrors (2*N) (by omega)).Core (sideReflection (regularCenter (2*N) i) w) →
          F w=a i*conj (B (sideReflection (regularCenter (2*N) i) w)))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0=0 ∧ (∀ z∈ball 0 1, deriv F z≠0) ∧
      scale N≤‖deriv F 0‖ ∧ (∀ z∈ball 0 1, F z^N≠1) ∧ F=ᶠ[𝓝 0] B := by
  let D := regularMirrors (2*N) (by omega)
  let T := fun i v ↦ a i*conj v
  let F := D.extend B T
  have un (i) : a i≠0 := by intro e; simpa [e,show N≠0 by omega] using unit i
  have reg (z : ℂ) (hz : ‖z‖<1) : UnramifiedAt F z := by
    apply D.extend_regular B T UnramifiedAt _ (regular_open _) (regular_border _) charts _ hz
    · intro f g x e hg
      exact ⟨hg.1.congr e.symm,e.deriv_eq ▸ hg.2⟩
    · intro i w small _ f good
      exact reflected_unramified (regularCenter_outside (show 3≤2*N by omega) i) small (un i) good
  have same : F =ᶠ[𝓝 0] B := by
    filter_upwards [zero_core_near (show 3≤2*N by omega),ball_mem_nhds (0:ℂ) one_pos] with w hw small
    exact D.extend_core B T (mem_ball_zero_iff.mp small) hw
  refine ⟨F,fun z hz ↦ (reg z (mem_ball_zero_iff.mp hz)).1,same.self_of_nhds.trans zero,
    fun z hz ↦ (reg z (mem_ball_zero_iff.mp hz)).2,same.deriv_eq ▸ slope,?_,same⟩
  intro z hz
  apply D.extend_preserves (P:=fun v ↦ v^N≠1) (mem_ball_zero_iff.mp hz) avoid
  intro i v nv e
  change (a i*conj v)^N=1 at e
  rw [mul_pow,unit,one_mul,← map_pow] at e
  exact nv (by simpa only [starRingEnd_self_apply,map_one] using congrArg conj e)

theorem disk_map_of_polygon_inverse {N : ℕ} (h : 2≤N) (B : ℂ → ℂ) (a : Fin (2*N) → ℂ)
    (unit : ∀ i, a i ^ N=1) (zero : B 0=0) (slope : scale N≤‖deriv B 0‖)
    (avoid : ∀ w, ‖w‖<1 → (regularMirrors (2*N) (by omega)).Core w → B w^N≠1)
    (charts : ∀ z, ‖z‖<1 → (regularMirrors (2*N) (by omega)).Core z →
      ∃ F : ℂ → ℂ, UnramifiedAt F z ∧ ∀ᶠ w in 𝓝 z,
        ((regularMirrors (2*N) (by omega)).Core w → F w=B w) ∧
        (∀ i, sidePower (regularCenter (2*N) i) w<0 →
          (regularMirrors (2*N) (by omega)).Core (sideReflection (regularCenter (2*N) i) w) →
          F w=a i*conj (B (sideReflection (regularCenter (2*N) i) w)))) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧ F 0=0 ∧ (∀ z∈ball 0 1, deriv F z≠0) ∧
      scale N≤‖deriv F 0‖ ∧ ∀ z∈ball 0 1, F z^N≠1 := by
  obtain ⟨F,an,fzero,et,sl,av,_⟩ := disk_map_of_polygon_inverse_germ h B a unit zero slope avoid charts
  exact ⟨F,an,fzero,et,sl,av⟩

end OggCES.CDT.Schwarz

