module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Convex.Contractible

/-! Full Taylor jets separate distinct analytic branches at a crossing.
Local analytic splittings, with repetitions allowed, give disjoint continuous
sheets of jets on the same open disk. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.AnalyticRootJets

open Filter Set Function
open scoped Topology

def jet (f : ℂ → ℂ) (z : ℂ) (n : ℕ) := iteratedDeriv n f z

theorem jet_eq_iff {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    jet f z = jet g z ↔ f =ᶠ[𝓝 z] g := by
  constructor
  · intro h
    have top : analyticOrderAt (f-g) z = ⊤ := by
      apply ENat.eq_top_iff_forall_ge.mpr
      intro n
      apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hg)).mpr
      intro i _
      rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
      exact sub_eq_zero.mpr (congrFun h i)
    exact (analyticOrderAt_eq_top.mp top).mono fun _ h ↦ sub_eq_zero.mp h
  · exact fun h ↦ funext fun n ↦ h.iteratedDeriv_eq n

theorem jet_continuousOn {f : ℂ → ℂ} {U : Set ℂ} (h : AnalyticOnNhd ℂ f U) :
    ContinuousOn (jet f) U := by
  intro z hz
  apply (continuousAt_pi.mpr (fun n ↦ ?_)).continuousWithinAt
  change ContinuousAt (iteratedDeriv n f) z
  suffices ∀ n, AnalyticAt ℂ (iteratedDeriv n f) z from (this n).continuousAt
  intro k
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h z hz
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

def fiber (Q : ℂ → Set ℂ) (z : ℂ) : Set (ℕ → ℂ) :=
  {v | ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ (∀ᶠ t in 𝓝 z, f t ∈ Q t) ∧ jet f z = v}

private theorem germ_in_list {I : Type} [Finite I] {G : I → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : ∀ i, AnalyticAt ℂ (G i) z)
    (values : ∀ᶠ t in 𝓝 z, ∃ i, f t = G i t) : ∃ i, f =ᶠ[𝓝 z] G i := by
  by_contra! h
  have excludes := Filter.eventually_all.mpr (fun i ↦ (hf.eventually_eq_or_eventually_ne (hg i)).resolve_left (h i))
  obtain ⟨t,all,⟨i,hit⟩⟩ := (excludes.and (values.filter_mono nhdsWithin_le_nhds)).exists
  exact all i hit

/-- Even when several roots pass through the same value, the jets of the
distinct branches enumerate exactly the fibers throughout a common disk. -/
theorem disk_sheets (Q : ℂ → Set ℂ) {c : ℂ} {r : ℝ} (hr : 0 < r) {I : Type} [Finite I]
    (F : I → ℂ → ℂ) (hol : ∀ i, AnalyticOnNhd ℂ (F i) (Metric.ball c r))
    (values : ∀ t ∈ Metric.ball c r, Set.range (fun i ↦ F i t) = Q t) :
    ∃ (J : Type) (_ : Fintype J) (B : J → ℂ → ℂ),
      (∀ j, AnalyticOnNhd ℂ (B j) (Metric.ball c r)) ∧
      ∀ t ∈ Metric.ball c r, Function.Injective (fun j ↦ jet (B j) t) ∧
        Set.range (fun j ↦ jet (B j) t) = fiber Q t := by
  classical
  let J := Set.range (fun i ↦ jet (F i) c)
  let _ : Fintype J := (Set.finite_range _).fintype
  let B (j : J) := F j.property.choose
  have center (j : J) : jet (B j) c = j.val := j.property.choose_spec
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have agree {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball c r)) (hg : AnalyticOnNhd ℂ g (Metric.ball c r))
      {a b : ℂ} (ha : a ∈ Metric.ball c r) (hb : b ∈ Metric.ball c r) (e : jet f a = jet g a) :
      jet f b = jet g b := by
    have eq := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball c r).isPreconnected ha
      ((jet_eq_iff (hf a ha) (hg a ha)).mp e)
    apply (jet_eq_iff (hf b hb) (hg b hb)).mpr
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with t ht
    exact eq ht
  refine ⟨J,inferInstance,B,fun j ↦ hol _,fun t ht ↦ ⟨?_,?_⟩⟩
  · intro j k e
    exact Subtype.ext ((center j).symm.trans ((agree (hol _) (hol _) ht hc e).trans (center k)))
  · ext v
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨B j,hol _ t ht,?_,rfl⟩
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      rw [← values s hs]
      exact ⟨_,rfl⟩
    · rintro ⟨f,hf,valid,rfl⟩
      have list : ∀ᶠ s in 𝓝 t, ∃ i, f s = F i s := by
        filter_upwards [valid,Metric.isOpen_ball.mem_nhds ht] with s hs hball
        rw [← values s hball] at hs
        obtain ⟨i,eqn⟩ := hs
        exact ⟨i,eqn.symm⟩
      obtain ⟨i,hi⟩ := germ_in_list hf (fun i ↦ hol i t ht) list
      let j : J := ⟨_,i,rfl⟩
      exact ⟨j,(agree (hol _) (hol i) hc ht (center j)).trans ((jet_eq_iff hf (hol i t ht)).mpr hi).symm⟩

end OggCES.J0.AnalyticRootJets

