module

public import OggCES.PowerSeriesMajorant
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-! Analytic local branches of a plane polynomial over the ordinary points
of its projection. Formal Hensel lifting and positive convergence identify
the actual complex power series, without a modularity assumption. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.ArchConvergence

open Polynomial Filter Function LaurentEvaluation
open scoped Topology PowerSeries

/-- At a simple root of the reduction of a monic polynomial over the
convergent series, Hensel lifting gives its unique convergent branch. -/
theorem unique_convergent_lift (P : convergentRing[X]) (mon : P.Monic) (c : ℂ)
    (ev : (P.map (PowerSeries.constantCoeff.comp convergentRing.subtype)).IsRoot c)
    (reg : ((P.map (PowerSeries.constantCoeff.comp convergentRing.subtype)).derivative).eval c ≠ 0) :
    ∃! u : Series, (P.map convergentRing.subtype).IsRoot u ∧ PowerSeries.constantCoeff u = c ∧ Converges u := by
  let q := P.map convergentRing.subtype
  let I : Ideal Series := Ideal.span {PowerSeries.X}
  let a₀ := PowerSeries.C c
  have residue (Q : Series[X]) (v : Series) : PowerSeries.constantCoeff (Q.eval v) =
      (Q.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff v) :=
    (Polynomial.eval_map_apply ..).symm
  have mem (x : Series) : x ∈ I ↔ PowerSeries.constantCoeff x = 0 := by
    change x ∈ Ideal.span {PowerSeries.X} ↔ _
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  have ec : PowerSeries.constantCoeff a₀ = c := PowerSeries.constantCoeff_C _
  have van : q.eval a₀ ∈ I := by
    apply (mem _).mpr
    simpa only [residue,ec,q,Polynomial.map_map] using! ev
  have nu {x : Series} (hx : PowerSeries.constantCoeff x = c) : IsUnit (q.derivative.eval x) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,residue,hx,← derivative_map]
    exact isUnit_iff_ne_zero.mpr (by simpa only [q,Polynomial.map_map] using reg)
  obtain ⟨u,root,hu⟩ := HenselianRing.is_henselian (I := I) q (mon.map _) a₀ van ((nu ec).map (Ideal.Quotient.mk I))
  have u₀ : PowerSeries.constantCoeff u = c := by
    have eq := (mem _).mp hu
    rwa [map_sub,ec,sub_eq_zero] at eq
  refine ⟨u,⟨root,u₀,algebraic_converges P mon.ne_zero (by simpa only [q,IsRoot,eval_map] using root)⟩,?_⟩
  rintro v ⟨rv,cv,_⟩
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub rv root _ (nu cv)
  simp [PowerSeries.isUnit_iff_constantCoeff,map_sub,u₀,cv]

/-- The analytic sum of an absolutely convergent formal Taylor series. -/
def diskSum (u : Series) (q : ℂ) := ∑' n : ℕ, u.coeff n*q^n

theorem analytic_sum {u : Series} (conv : Converges u) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ (diskSum u) (Metric.ball 0 r) ∧
      ∀ q : ℂ, ‖q‖ < r → HasSum (fun n : ℕ ↦ u.coeff n*q^n) (diskSum u q) := by
  obtain ⟨r,hr,s⟩ := conv
  let R : NNReal := ⟨r,hr.le⟩
  let S := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ u.coeff n)
  have sums (q : ℂ) (hq : ‖q‖ < r) : HasSum (fun n : ℕ ↦ u.coeff n*q^n) (diskSum u q) :=
    (Summable.of_norm ((summable_smaller (norm_nonneg q) hq.le s).congr fun n ↦ by simp [weight])).hasSum
  have p : HasFPowerSeriesOnBall (diskSum u) S 0 R := by
    constructor
    · apply FormalMultilinearSeries.le_radius_of_summable
      change Summable (fun n ↦ ‖S n‖ * r^n)
      simpa [S] using (show Summable (fun n ↦ ‖u.coeff n‖ * r^n) from s)
    · exact_mod_cast hr
    · intro q hq
      rw [Metric.eball_coe,mem_ball_zero_iff] at hq
      simpa [S,mul_comm] using sums q hq
  exact ⟨r,hr,by simpa only [Metric.eball_coe,show (R:ℝ) = r from rfl] using p.analyticOnNhd,sums⟩

private theorem evaluates_regular {u : Series} {q b : ℂ} (h : HasSum (fun n : ℕ ↦ u.coeff n*q^n) b) :
    Evaluates (u : LaurentSeries ℂ) q b := by
  apply (Int.ofNat_injective.hasSum_iff _).mp
  · exact h.congr_fun fun n ↦ by simp [PowerSeries.coeff_coe]
  · intro i hi
    have ni : i < 0 := by
      by_contra! pos
      exact hi ⟨i.toNat,Int.toNat_of_nonneg pos⟩
    simp [PowerSeries.coeff_coe,ni]

private def constMap : ℂ →+* convergentRing := PowerSeries.C.codRestrict _ converges_C

@[simp] private theorem val_constMap (a : ℂ) : (constMap a).val = PowerSeries.C a := rfl

private def shiftMap (β : ℂ) : ℂ[X] →+* convergentRing :=
  eval₂RingHom constMap (⟨PowerSeries.X,by change Converges _; simpa using converges_polynomial (Polynomial.X : ℂ[X])⟩ + constMap β)

/-- A simple point of a plane curve P(j,Y)=0 has a holomorphic complex
branch over a genuine open disc in the j-coordinate. -/
theorem ordinary_branch (P : ℂ[X][X]) (mon : P.Monic) (β c : ℂ)
    (ev : (P.map (evalRingHom β)).IsRoot c)
    (reg : (P.map (evalRingHom β)).derivative.eval c ≠ 0) :
    ∃ (F : ℂ → ℂ) (r : ℝ), 0 < r ∧ F β = c ∧ AnalyticOnNhd ℂ F (Metric.ball β r) ∧
      ∀ z ∈ Metric.ball β r, (P.map (evalRingHom z)).IsRoot (F z) := by
  let Q := P.map (shiftMap β)
  let co := PowerSeries.constantCoeff.comp convergentRing.subtype
  have eq : co.comp (shiftMap β) = evalRingHom β := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [co,shiftMap]
    · simp [co,shiftMap]
  have red : Q.map co = P.map (evalRingHom β) := by simp only [Q,Polynomial.map_map,eq]
  obtain ⟨u,⟨ru,uc,cu⟩,_⟩ := unique_convergent_lift Q (mon.map _) c (red ▸ ev) (red ▸ reg)
  obtain ⟨r,hr,an,sums⟩ := analytic_sum cu
  let F (z : ℂ) := diskSum u (z-β)
  have F₀ : F β = c := by
    simp only [F,sub_self,diskSum]
    rw [tsum_eq_single 0]
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using uc
    · intro n ne; simp [zero_pow ne]
  refine ⟨F,r,hr,F₀,fun z hz ↦ ?_,fun z hz ↦ ?_⟩
  · have d : z-β ∈ Metric.ball (0:ℂ) r := by simpa [mem_ball_zero_iff,Metric.mem_ball,dist_eq_norm] using hz
    exact (an _ d).comp (f := fun t : ℂ ↦ t-β) ((analyticAt_id.sub analyticAt_const) : AnalyticAt ℂ (fun t : ℂ ↦ t-β) z)
  · by_cases same : z=β
    · simpa [same,F₀] using ev
    let q := z-β
    have nq : q ≠ 0 := sub_ne_zero.mpr same
    have hq : ‖q‖ < r := by simpa only [q,Metric.mem_ball,dist_eq_norm] using hz
    let J := (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.X + PowerSeries.C β)
    have ej : Evaluates J q z := by
      rw [show J = HahnSeries.single 1 1 + HahnSeries.C β by simp [J,HahnSeries.ofPowerSeries_X]]
      have e : Evaluates (HahnSeries.single (1:ℤ) (1:ℂ)) q q := by
        unfold Evaluates
        apply (hasSum_ite_eq (1:ℤ) q).congr_fun
        intro n
        by_cases n=1 <;> simp [*]
      simpa only [q,sub_add_cancel] using e.add (eval_C β q)
    have evU := evaluates_regular (sums q hq)
    have v := LaurentEvaluation.eval₂vars nq ej evU P
    have comp : ((HahnSeries.ofPowerSeries ℤ ℂ).comp convergentRing.subtype).comp (shiftMap β) = eval₂RingHom HahnSeries.C J := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [shiftMap]
      · simp [J,shiftMap]
    have zero := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (show (Q.map convergentRing.subtype).eval u = 0 from ru)
    rw [Polynomial.eval_map,Polynomial.hom_eval₂,show Q = P.map (shiftMap β) from rfl,Polynomial.eval₂_map,comp,map_zero] at zero
    change LaurentDescent.eval₂vars J (u : LaurentSeries ℂ) P = 0 at zero
    rw [zero] at v
    exact v.unique (by simp)

/-- Near an ordinary value every root has a distinct analytic continuation,
and these branches exhaust the full fibre at every point in one common disc. -/
theorem ordinary_enumeration (P : ℂ[X][X]) (mon : P.Monic) (β : ℂ)
    (sep : (P.map (evalRingHom β)).Separable) :
    ∃ (I : Type) (_ : Fintype I) (F : I → ℂ → ℂ) (r : ℝ),
      0 < r ∧ (∀ i, AnalyticOnNhd ℂ (F i) (Metric.ball β r)) ∧
      ∀ z ∈ Metric.ball β r, Injective (fun i ↦ F i z) ∧
        Set.range (fun i ↦ F i z) = {c : ℂ | (P.map (evalRingHom z)).IsRoot c} := by
  classical
  let Q (z : ℂ) := P.map (evalRingHom z)
  let S (z : ℂ) := (Q z).roots.toFinset
  let I := ↥(S β)
  have mem (z c : ℂ) : c ∈ S z ↔ (Q z).IsRoot c := by
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots (mon.map (evalRingHom z)).ne_zero)
  have reg (i : I) : (Q β).derivative.eval i.val ≠ 0 := by
    simpa only [Polynomial.eval₂_id] using sep.eval₂_derivative_ne_zero (RingHom.id ℂ) ((mem β i).mp i.property)
  choose F radii pos center analytic root using fun i : I ↦ ordinary_branch P mon β i (mem β i |>.mp i.property) (reg i)
  have sepNear (i j : I) : ∀ᶠ z in 𝓝 β, i ≠ j → F i z ≠ F j z := by
    by_cases e : i=j
    · simp [e]
    · have base : F i β ≠ F j β := by simpa only [center] using (Subtype.val_injective.ne e)
      have near := ((analytic i β (Metric.mem_ball_self (pos i))).continuousAt.sub
        (analytic j β (Metric.mem_ball_self (pos j))).continuousAt).eventually_ne (sub_ne_zero.mpr base)
      exact near.mono fun _ hz _ ↦ sub_ne_zero.mp hz
  have good : ∀ᶠ z in 𝓝 β, (∀ i : I, z ∈ Metric.ball β (radii i)) ∧ Injective (fun i ↦ F i z) := by
    have hr := (Filter.eventually_all).mpr fun i : I ↦ Metric.ball_mem_nhds β (pos i)
    have hs := (Filter.eventually_all).mpr fun i : I ↦ (Filter.eventually_all).mpr (sepNear i)
    exact (hr.and hs).mono fun z h ↦ ⟨h.1,fun i j ↦ not_imp_not.mp (h.2 i j)⟩
  obtain ⟨r,hr,g⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨I,inferInstance,F,r,hr,fun i z hz ↦ analytic i z ((g hz).1 i),fun z hz ↦ ⟨(g hz).2,?_⟩⟩
  let im := Finset.univ.image (fun i : I ↦ F i z)
  have inc : im ⊆ S z := by
    rintro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (mem z _).mpr (root i z ((g hz).1 i))
  have card : im.card = P.natDegree := by
    rw [show im.card = Fintype.card I from Finset.card_image_of_injective _ (g hz).2]
    change Fintype.card ↥(S β) = _
    rw [Fintype.card_coe,show (S β).card = (Q β).roots.card from Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,mon.natDegree_map]
  have same : im = S z := Finset.eq_of_subset_of_card_le inc <| by
    rw [card]
    exact (Multiset.toFinset_card_le _).trans ((Q z).card_roots' |>.trans_eq (mon.natDegree_map _))
  ext y
  calc y ∈ Set.range (fun i : I ↦ F i z) ↔ y ∈ im := by simp [im]
       _ ↔ y ∈ S z := by rw [same]
       _ ↔ _ := mem z y

abbrev curve (P : ℂ[X][X]) := {z : ℂ × ℂ // (P.map (evalRingHom z.1)).IsRoot z.2}

def projection (P : ℂ[X][X]) (z : curve P) : ℂ := z.val.1

def ordinary (P : ℂ[X][X]) := {β : ℂ | (P.map (evalRingHom β)).Separable}

/-- The genuine complex plane curve, with its subspace topology, is a covering
over its ordinary values. The sheets are the convergent Hensel branches. -/
theorem covering_ordinary (P : ℂ[X][X]) (mon : P.Monic) :
    IsCoveringMapOn (projection P) (ordinary P) := by
  classical
  intro β hβ
  obtain ⟨I,fi,F,r,hr,an,data⟩ := ordinary_enumeration P mon β hβ
  let _ : TopologicalSpace I := ⊥
  let _ : DiscreteTopology I := ⟨rfl⟩
  let U := Metric.ball β r
  let V := projection P ⁻¹' U
  let pi (z : V) : U := ⟨z.val.val.1,z.property⟩
  let val (z : V) : ℂ := z.val.val.2
  have cp : Continuous pi := (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have cv : Continuous val := continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have eqv (i : I) : Continuous (fun z : U ↦ F i z.val) :=
    continuousOn_iff_continuous_domRestrict.mp ((an i).continuousOn)
  have fiber (z : V) : ∃ i : I, F i (pi z).val = val z := by
    apply (show val z ∈ Set.range (fun i ↦ F i (pi z).val) from ?_)
    rw [(data (pi z).val z.property).2]
    exact z.val.property
  let idx (z : V) := (fiber z).choose
  have idxF (z : V) : F (idx z) (pi z).val = val z := (fiber z).choose_spec
  have idx_unique (z : V) (i : I) (eq : F i (pi z).val = val z) : i = idx z :=
    (data _ z.property).1 (eq.trans (idxF z).symm)
  have localIdx : Continuous idx := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [ContinuousAt,nhds_discrete I,tendsto_pure]
    have each (i : I) : ∀ᶠ y in 𝓝 z, i ≠ idx z → F i (pi y).val ≠ val y := by
      by_cases e : i = idx z
      · simp [e]
      · have ne : F i (pi z).val - val z ≠ 0 := sub_ne_zero.mpr fun e' ↦ e (idx_unique z i e')
        have near := (((eqv i).comp cp).continuousAt (x := z)).sub cv.continuousAt
        exact (near.eventually_ne ne).mono fun _ v _ ↦ sub_ne_zero.mp v
    filter_upwards [(Filter.eventually_all).mpr each] with y hy
    exact not_not.mp fun ne ↦ hy (idx y) ne (idxF y)
  let sectionF (z : U) (i : I) : V :=
    ⟨⟨(z.val,F i z.val),by
      change F i z.val ∈ {c : ℂ | (P.map (evalRingHom z.val)).IsRoot c}
      rw [← (data z.val z.property).2]
      exact Set.mem_range_self i⟩,z.property⟩
  have csec (i : I) : Continuous (fun z : U ↦ sectionF z i) :=
    ((continuous_subtypeVal.prodMk (eqv i)).subtype_mk _).subtype_mk _
  let homeo : V ≃ₜ U × I := {
    toFun z := (pi z,idx z)
    invFun pair := sectionF pair.1 pair.2
    left_inv z := Subtype.ext (Subtype.ext (Prod.ext rfl (idxF z)))
    right_inv pair := Prod.ext rfl (idx_unique (sectionF pair.1 pair.2) pair.2 rfl).symm
    continuous_toFun := cp.prodMk localIdx
    continuous_invFun := continuous_iff_continuousAt.mpr fun pair ↦
      (continuousAt_prod_of_discrete_right.mpr ((csec pair.2).continuousAt)) }
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  exact ⟨inferInstance,U,Metric.mem_ball_self hr,Metric.isOpen_ball,
    Metric.isOpen_ball.preimage (continuous_fst.comp continuous_subtypeVal),homeo,fun _ ↦ rfl⟩

/-- An initial root continues uniquely along any path that stays over
ordinary values. -/
theorem lift_ordinary_path (P : ℂ[X][X]) (mon : P.Monic) (g : C(unitInterval,ℂ))
    (hg : ∀ t, g t ∈ ordinary P) (c : ℂ) (hc : (P.map (evalRingHom (g 0))).IsRoot c) :
    ∃! F : C(unitInterval,curve P), F 0 = ⟨(g 0,c),hc⟩ ∧ projection P ∘ F = g := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : LocallyPathConnectedSpace unitInterval := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  exact (covering_ordinary P mon).existsUnique_continuousMap_lifts g rfl hg

end OggCES.J0.ArchConvergence
