module
public import OggCES.CDTDiskReflection

/-! A single-valued extension by successive disk reflections. Local charts at
the boundary and transport of regularity along a side suffice on the whole disk. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.Schwarz.DiskMirrors
open Set Metric Filter
open scoped Topology
variable {I : Type*} {V : Type*} (D : DiskMirrors I)

def Core (z : ℂ) : Prop := ∀ i, z∉D.active i

inductive Value (B : ℂ → V) (T : I → V → V) : ℂ → V → Prop
  | core {z} (stop : D.Core z) : Value B T z (B z)
  | side {z a} (i : I) (active : z∈D.active i) (next : Value B T (D.reflect i z) a) :
      Value B T z (T i a)

private theorem active_unique {z : ℂ} (hz : ‖z‖<1) {i j : I}
    (a : z∈D.active i) (b : z∈D.active j) : i=j :=
  by_contra fun ne ↦ D.disjoint_cap i j ne z hz (D.active_subset _ a) (D.active_subset _ b)

variable {B : ℂ → V} {T : I → V → V}

theorem Value.unique {z : ℂ} {a : V} (h : D.Value B T z a) (hz : ‖z‖<1)
    {b : V} (other : D.Value B T z b) : a=b := by
  induction h generalizing b with
  | core stop =>
    cases other with
    | core => rfl
    | side j active _ => exact (stop j active).elim
  | side i active next ih =>
    cases other with
    | core stop => exact (stop i active).elim
    | side j other rec =>
      obtain rfl := D.active_unique hz active other
      exact congrArg _ (ih ((D.decrease _ _ hz (D.active_subset _ active)).trans_lt hz) rec)

variable [Fintype I]

theorem exists_value (B : ℂ → V) (T : I → V → V) {z : ℂ} (hz : ‖z‖<1) :
    ∃ a, D.Value B T z a := by
  obtain ⟨y,path,size,done⟩ := D.terminates hz
  clear size
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,.core done⟩
  | head step _ ih =>
    obtain ⟨i,active,rfl⟩ := step
    obtain ⟨a,va⟩ := ih ((D.decrease _ _ hz (D.active_subset _ active)).trans_lt hz)
    exact ⟨_,.side i active va⟩

def extend (B : ℂ → V) (T : I → V → V) (z : ℂ) : V :=
  if hz : ‖z‖<1 then (D.exists_value B T hz).choose else B z

theorem extend_value (B : ℂ → V) (T : I → V → V) {z : ℂ} (hz : ‖z‖<1) :
    D.Value B T z (D.extend B T z) := by
  rw [extend,dite_eq_left hz]
  exact (D.exists_value B T hz).choose_spec

theorem extend_core (B : ℂ → V) (T : I → V → V) {z : ℂ} (hz : ‖z‖<1) (core : D.Core z) :
    D.extend B T z=B z := (D.extend_value B T hz).unique D hz (.core core)

theorem extend_side (B : ℂ → V) (T : I → V → V) {z : ℂ} (hz : ‖z‖<1) (i : I) (h : z∈D.active i) :
    D.extend B T z=T i (D.extend B T (D.reflect i z)) := (D.extend_value B T hz).unique D hz
  (.side i h (D.extend_value _ _ ((D.decrease _ _ hz (D.active_subset _ h)).trans_lt hz)))

theorem extend_preserves (P : V → Prop) {z : ℂ} (hz : ‖z‖<1) (core : ∀ w, ‖w‖<1 → D.Core w → P (B w))
    (side : ∀ i a, P a → P (T i a)) : P (D.extend B T z) := by
  have ev := D.extend_value B T hz
  generalize ea : D.extend B T z=a at ev ⊢
  clear ea
  induction ev with
  | core done => exact core _ hz done
  | side i active _ ih => exact side i _ (ih ((D.decrease _ _ hz (D.active_subset _ active)).trans_lt hz))

omit [Fintype I] in
private theorem near_outside {z : ℂ} (hz : ‖z‖<1) {i : I} (outside : z∉D.cap i) :
    ∀ᶠ w in 𝓝 z, w∉D.cap i := by
  obtain ⟨r,zr,r1⟩ := exists_between hz
  have cl := D.closed_cap i r r1
  have nh := cl.isOpen_compl.mem_nhds (x:=z) (show z∉closedBall 0 r ∩ D.cap i from fun h ↦ outside h.2)
  filter_upwards [nh,continuous_norm.continuousAt.tendsto.eventually_lt_const zr] with w out small
  exact fun h ↦ out ⟨mem_closedBall_zero_iff.mpr small.le,h⟩

theorem near_core {z : ℂ} (hz : ‖z‖<1) (stop : D.Core z)
    (border : ∀ i w, ‖w‖<1 → w∈D.cap i → w∉D.active i → D.reflect i w=w) :
    ∀ᶠ w in 𝓝 z, ∀ i, w∈D.active i → D.Core (D.reflect i w) := by
  classical
  apply eventually_all.mpr
  intro i
  suffices h : ∀ᶠ w in 𝓝 z, ∀ j, w∈D.active i → D.reflect i w∉D.active j from
    h.mono (fun w hw ha j ↦ hw j ha)
  apply eventually_all.mpr
  intro j
  by_cases eqn : i=j
  · subst j
    exact (continuous_norm.continuousAt.tendsto.eventually_lt_const hz).mono fun w hw ↦ D.leaves_active i w hw
  by_cases hit : z∈D.cap i
  · have away := D.near_outside hz (D.disjoint_cap i j eqn z hz hit)
    have cont := (D.continuous_reflect i).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    have eqn' := border i z hz hit (stop i)
    rw [← eqn'] at away
    exact (cont.tendsto.eventually away).mono fun _ hw _ h ↦ hw (D.active_subset _ h)
  · exact (D.near_outside hz hit).mono fun _ hw ha ↦ (hw (D.active_subset _ ha)).elim

/-- Local regularity, including several simultaneous assertions such as
holomorphy and a nonzero derivative, propagates across the whole open disk. -/
theorem extend_regular (B : ℂ → V) (T : I → V → V) (P : (ℂ → V) → ℂ → Prop)
    (congr : ∀ {f g : ℂ → V} {z}, f =ᶠ[𝓝 z] g → P g z → P f z)
    (openCap : ∀ i, IsOpen (D.active i))
    (border : ∀ i w, ‖w‖<1 → w∈D.cap i → w∉D.active i → D.reflect i w=w)
    (chart : ∀ z, ‖z‖<1 → D.Core z → ∃ A : ℂ → V, P A z ∧ ∀ᶠ w in 𝓝 z,
      (D.Core w → A w=B w) ∧ (∀ i, w∈D.active i → D.Core (D.reflect i w) → A w=T i (B (D.reflect i w))))
    (transfer : ∀ i z, ‖z‖<1 → z∈D.active i → ∀ f, P f (D.reflect i z) → P (fun w ↦ T i (f (D.reflect i w))) z)
    {z : ℂ} (hz : ‖z‖<1) : P (D.extend B T) z := by
  have ev := D.extend_value B T hz
  generalize ea : D.extend B T z=a at ev
  clear ea
  induction ev with
  | core stop =>
    obtain ⟨A,good,localChart⟩ := chart _ hz stop
    apply congr _ good
    filter_upwards [D.near_core hz stop border,localChart,continuous_norm.continuousAt.tendsto.eventually_lt_const hz] with w next law small
    by_cases stop' : D.Core w
    · exact (D.extend_core _ _ small stop').trans (law.1 stop').symm
    · obtain ⟨i,act⟩ : ∃ i, w∈D.active i := by simpa [Core] using stop'
      rw [D.extend_side _ _ small i act,D.extend_core _ _ ((D.decrease _ _ small (D.active_subset _ act)).trans_lt small) (next i act)]
      exact (law.2 i act (next i act)).symm
  | side i active _ ih =>
    apply congr _ (transfer i _ hz active _ (ih ((D.decrease _ _ hz (D.active_subset _ active)).trans_lt hz)))
    filter_upwards [(openCap i).mem_nhds active,continuous_norm.continuousAt.tendsto.eventually_lt_const hz] with w act small
    exact D.extend_side _ _ small i act

end OggCES.CDT.Schwarz.DiskMirrors

