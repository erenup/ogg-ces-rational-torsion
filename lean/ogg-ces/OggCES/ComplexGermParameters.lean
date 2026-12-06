import OggCES.ComplexNormalizedPoint
import OggCES.ArchOrbitLocalCoordinates

/-! Analytic coordinates for positive-order germs on the complex normalization. -/

section
noncomputable section
namespace OggCES.J0.DiscCenter
open Filter Function
open scoped Topology

theorem small_iff_tendsto {b : ℂ} (g : germs b) :
    germValuation b g < 1 ↔ g.val.Tendsto (𝓝 0) := by
  obtain ⟨_,F,m,rfl⟩ := g
  change expNegOrder (meromorphicOrderAt F b) < 1 ↔ Tendsto F (𝓝[≠] b) (𝓝 0)
  exact TatePoint.val_pos.trans (tendsto_zero_iff_meromorphicOrderAt_pos m).symm

structure Param (b : ℂ) where
  chart : ℂ → ℂ
  analytic : AnalyticAt ℂ chart 0
  center : chart 0 = b
  punctured : Tendsto chart (𝓝[≠] 0) (𝓝[≠] b)

variable {b : ℂ}
def Param.pull (p : Param b) : germs b →+* germs (0:ℂ) where
  toFun x := ⟨x.val.compTendsto _ p.punctured,by
    obtain ⟨F,m,eq⟩ := x.property
    rw [← eq]
    refine ⟨F ∘ p.chart,?_,rfl⟩
    exact (p.center.symm ▸ m).comp_analyticAt p.analytic⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := by rintro ⟨_,F,_,rfl⟩ ⟨_,G,_,rfl⟩; rfl
  map_add' := by rintro ⟨_,F,_,rfl⟩ ⟨_,G,_,rfl⟩; rfl

theorem Param.limit (p : Param b) (g : germs b) {c : ℂ} (lim : g.val.Tendsto (𝓝 c)) :
    (p.pull g).val.Tendsto (𝓝 c) := by
  obtain ⟨_,F,_,rfl⟩ := g
  exact (Germ.coe_tendsto.mp lim).comp p.punctured

theorem power_punctured {e : ℕ} (he : 0<e) :
    Tendsto (fun t : ℂ ↦ t^e) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have h : Continuous (fun t : ℂ ↦ t^e) := by fun_prop
    simpa only [zero_pow he.ne'] using (h.tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t nt
    exact pow_ne_zero e nt

def Param.power (p : Param b) (e : ℕ) (he : 0<e) : Param b where
  chart t := p.chart (t^e)
  center := by simp [he.ne',p.center]
  analytic := by
    apply AnalyticAt.comp (g:=p.chart) (f:=fun t : ℂ ↦ t^e)
    · simpa only [zero_pow he.ne'] using p.analytic
    · fun_prop
  punctured := p.punctured.comp (power_punctured he)

theorem exists_parameter {g : germs b} (ng : g ≠ 0) (small : germValuation b g < 1) :
    ∃ (e : ℕ) (_ : 0<e) (p : Param b), (p.pull g).val =
      ((fun t : ℂ ↦ t^e) : Germ (𝓝[≠] (0:ℂ)) ℂ) := by
  obtain ⟨_,F,m,rfl⟩ := g
  change expNegOrder (meromorphicOrderAt F b) < 1 at small
  have pos := TatePoint.val_pos.mp small
  let H := toMeromorphicNFAt F b
  have hol : AnalyticAt ℂ H b := m.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp pos.le
  have ev : F =ᶠ[𝓝[≠] b] H := m.eq_nhdsNE_toMeromorphicNFAt
  have zero : H b=0 := tendsto_nhds_unique (hol.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((tendsto_zero_iff_meromorphicOrderAt_pos m).mpr pos).congr' ev)
  have finite : analyticOrderAt (fun t ↦ H t-H b) b ≠ ⊤ := by
    intro h
    apply ng
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [ev,mem_nhdsWithin_of_mem_nhds (analyticOrderAt_eq_top.mp h)] with w fw hw
    simpa only [fw,zero,sub_zero,Pi.zero_apply] using hw
  let e := analyticOrderNatAt (fun t ↦ H t-H b) b
  have ep : 0 < e := Nat.pos_of_ne_zero fun ez ↦ by
    have ord := Nat.cast_analyticOrderNatAt finite
    change (e:ℕ∞) = _ at ord
    rw [ez,Nat.cast_zero] at ord
    exact ((hol.sub analyticAt_const).analyticOrderAt_eq_zero.mp ord.symm) (sub_self _)
  obtain ⟨_,p,_,_,ap,pc,_,id⟩ := ArchConvergence.ramified_coordinates b hol finite
  have near : ∀ᶠ t in 𝓝 (0:ℂ), H (p t) = t^e := by
    filter_upwards [id] with t ht
    change H (p t) = H b + t^e at ht
    simpa only [zero,zero_add] using ht
  have punct : Tendsto p (𝓝[≠] 0) (𝓝[≠] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [pc] using ap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds near] with t nt ht
    intro eq
    change p t = b at eq
    exact pow_ne_zero e nt (by simpa only [eq,zero] using ht.symm)
  refine ⟨e,ep,⟨p,ap,pc,punct⟩,Germ.coe_eq.mpr ?_⟩
  filter_upwards [punct.eventually ev,mem_nhdsWithin_of_mem_nhds near] with t h₁ h₂
  exact h₁.trans h₂

theorem parameter_pair {b c : ℂ} {u : germs b} {v : germs c}
    (nu : u≠0) (nv : v≠0) (hu : germValuation b u<1) (hv : germValuation c v<1) :
    ∃ (p : Param b) (q : Param c), p.pull u = q.pull v ∧ germValuation 0 (p.pull u)<1 := by
  obtain ⟨e,ep,p,hp⟩ := exists_parameter nu hu
  obtain ⟨d,dp,q,hq⟩ := exists_parameter nv hv
  let P := p.power d dp
  let Q := q.power e ep
  refine ⟨P,Q,?_,(small_iff_tendsto _).mpr (P.limit u ((small_iff_tendsto _).mp hu))⟩
  apply Subtype.ext
  have lift (pt : ℂ) (R : Param pt) (x : germs pt) {r s : ℕ} (hs : 0<s)
      (eq : (R.pull x).val = ((fun t : ℂ ↦ t^r) : Germ (𝓝[≠] (0:ℂ)) ℂ)) :
      ((R.power s hs).pull x).val = ((fun t : ℂ ↦ t^(s*r)) : Germ (𝓝[≠] (0:ℂ)) ℂ) := by
    obtain ⟨_,F,_,rfl⟩ := x
    have e' := (power_punctured hs).eventually (Germ.coe_eq.mp eq)
    apply Germ.coe_eq.mpr
    filter_upwards [e'] with t ht
    exact ht.trans (pow_mul t s r).symm
  exact (lift _ _ _ dp hp).trans ((Nat.mul_comm d e) ▸ (lift _ _ _ ep hq).symm)

end OggCES.J0.DiscCenter
