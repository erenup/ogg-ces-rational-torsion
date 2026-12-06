module

public import OggCES.WeakOrbitDescent
public import OggCES.MeromorphicModularity
public import OggCES.EmbeddingTraceCDT
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! A single-valued holomorphic continuation of an algebraic Fourier branch
over the j-line has a finite modular orbit. -/
@[expose] public section
noncomputable section

namespace OggCES.J0.AlgebraicContinuation

open UpperHalfPlane Function Polynomial ModularForm TraceCongruence Filter
open scoped MatrixGroups Manifold Topology

def holFunctions : Subring (ℍ → ℂ) where
  carrier := {F | MDiff F}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := MDifferentiable.add
  mul_mem' := MDifferentiable.mul
  neg_mem' := MDifferentiable.neg

private theorem analytic {f : ℍ → ℂ} (df : MDiff f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) {z | 0 < z.im} := fun _ h ↦
  (UpperHalfPlane.mdifferentiable_iff.mp df).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds h)

instance : NoZeroDivisors holFunctions where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro f g fg
    have zero (z : ℂ) (hz : 0 < z.im) : (f.val ∘ ofComplex) z * (g.val ∘ ofComplex) z = 0 :=
      congrFun (congrArg Subtype.val fg) (ofComplex z)
    rcases (analytic f.property).eq_zero_or_eq_zero_of_mul_eq_zero (analytic g.property)
      zero (convex_halfSpace_im_gt 0).isPreconnected with e | e
    · exact Or.inl (Subtype.ext (funext fun z ↦ by simpa using e z z.im_pos))
    · exact Or.inr (Subtype.ext (funext fun z ↦ by simpa using e z z.im_pos))

instance : IsDomain holFunctions := NoZeroDivisors.to_isDomain _

private def polynomialAtJ : ℂ[X] →+* holFunctions :=
  evalAtJ.codRestrict holFunctions fun p ↦ by
    apply UpperHalfPlane.mdifferentiable_iff.mpr
    have a := analytic analyticJ_holomorphic
    exact fun z hz ↦ ((p.differentiable.analyticAt _).comp (a z hz)).differentiableAt.differentiableWithinAt

private def pull (g : SL(2,ℤ)) (F : holFunctions) : holFunctions :=
  by
  have dif (t : SL(2,ℤ)) : MDiff (fun z : ℍ ↦ t • z) := mdifferentiable_smul (g := t)
    (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ t).det : ℝ); simp)
  exact ⟨fun z ↦ F.val (g⁻¹ • z), F.property.comp (dif g⁻¹)⟩

private abbrev branches (P : ℂ[X][X]) := {F : holFunctions // (P.map polynomialAtJ).IsRoot F}

private theorem root_iff (P : ℂ[X][X]) (F : holFunctions) : (P.map polynomialAtJ).IsRoot F ↔
    ∀ z : ℍ, (P.map (evalRingHom (analyticJ z))).eval (F.val z) = 0 := by
  let ev (z : ℍ) := (Pi.evalRingHom _ z).comp holFunctions.subtype
  have e (z : ℍ) : ev z ((P.map polynomialAtJ).eval F) =
      (P.map (evalRingHom (analyticJ z))).eval (F.val z) := by
    rw [← Polynomial.eval_map_apply, Polynomial.map_map]
    rfl
  constructor
  · intro h z
    rw [← e,show (P.map polynomialAtJ).eval F = 0 from h,map_zero]
  · intro h
    apply Subtype.ext
    exact funext fun z ↦ (e z).trans (h z)

private instance (P : ℂ[X][X]) : MulAction SL(2,ℤ) (branches P) where
  smul g F := ⟨pull g F.val,(root_iff _ _).mpr fun z ↦ by
    have e := (root_iff _ _).mp F.property (g⁻¹ • z)
    change (P.map (evalRingHom (analyticJ z))).eval (F.val.val (g⁻¹ • z)) = 0
    simpa only [analyticJ_invariant] using e⟩
  one_smul F := Subtype.ext (Subtype.ext (funext fun z ↦ by
    change F.val.val ((1 : SL(2,ℤ))⁻¹ • z) = _
    simp))
  mul_smul g h F := Subtype.ext (Subtype.ext (funext fun z ↦ by
    change F.val.val ((g*h)⁻¹ • z) = F.val.val (h⁻¹ • (g⁻¹ • z))
    simp [mul_smul]))

/-- A globally holomorphic root of a monic polynomial over ℂ[j] really is
invariant under a subgroup of finite index in SL₂(ℤ). -/
theorem finiteIndex_of_continuation {P : ℂ[X][X]} (hm : P.Monic) {F : ℍ → ℂ} (hol : MDiff F)
    (eqn : ∀ z : ℍ, (P.map (evalRingHom (analyticJ z))).eval (F z) = 0) :
    ∃ Γ : Subgroup SL(2,ℤ), Γ.FiniteIndex ∧ ∀ g ∈ Γ, F ∣[(0:ℤ)] g = F := by
  classical
  let v : branches P := ⟨⟨F,hol⟩,(root_iff _ _).mpr eqn⟩
  have finite : Finite (branches P) := by
    let q := P.map polynomialAtJ
    have nz : q ≠ 0 := (hm.map _).ne_zero
    let inc (x : branches P) : {y : holFunctions // y ∈ q.roots.toFinset} :=
      ⟨x.val,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr x.property)⟩
    exact Finite.of_injective inc fun a b e ↦ Subtype.ext (congrArg (fun y : {u : holFunctions // u ∈ q.roots.toFinset} ↦ y.val) e)
  let Γ := MulAction.stabilizer SL(2,ℤ) v
  have fi : Γ.FiniteIndex := by
    apply Subgroup.finiteIndex_iff.mpr
    rw [MulAction.index_stabilizer]
    exact (Set.ncard_pos (Set.toFinite _) ).mpr ⟨v, MulAction.mem_orbit_self v⟩ |>.ne'
  refine ⟨Γ,fi,fun g hg ↦ ?_⟩
  have hv : g⁻¹ • v = v := Γ.inv_mem hg
  have e := congrArg (fun x : branches P ↦ x.val.val) hv
  ext z
  have hval := congrFun e z
  change F ((g⁻¹)⁻¹ • z) = F z at hval
  simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one, inv_inv] using hval

/-- A single-valued branch holomorphic on a punctured disc and integral over
the meromorphic germs is meromorphic at the puncture. -/
theorem meromorphic_of_monic {F : ℂ → ℂ} {p : ℂ → ℂ[X]} {m : ℕ}
    (diff : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ F z)
    (mon : ∀ z, (p z).Monic) (degree : ∀ z, (p z).natDegree = m)
    (coeff : ∀ i, MeromorphicAt (fun z ↦ (p z).coeff i) 0)
    (root : ∀ᶠ z in 𝓝[≠] (0:ℂ), (p z).IsRoot (F z)) : MeromorphicAt F 0 := by
  classical
  choose k analyticPart using coeff
  let M := (Finset.range m).sum k + 1
  have mpos : 0 < M := Nat.succ_pos _
  have van (i : ℕ) (hi : i ∈ Finset.range m) :
      Tendsto (fun z : ℂ ↦ ‖z‖^M * ‖(p z).coeff i‖) (𝓝[≠] 0) (𝓝 0) := by
    have le : k i ≤ (Finset.range m).sum k := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) hi
    have lt : k i < M := Nat.lt_succ_of_le le
    have ak : AnalyticAt ℂ (fun z : ℂ ↦ z^(k i) * (p z).coeff i) 0 := by simpa using analyticPart i
    let d := M-k i
    have pos : d ≠ 0 := Nat.sub_ne_zero_of_lt lt
    have lim : Tendsto (fun z : ℂ ↦ z^M * (p z).coeff i) (𝓝 0) (𝓝 0) := by
      have e (z : ℂ) : z^M * (p z).coeff i = z^d * (z^(k i) * (p z).coeff i) := by
        rw [← mul_assoc,← pow_add, Nat.sub_add_cancel lt.le]
      simpa only [e,Pi.pow_apply,id_eq,zero_pow pos,zero_mul] using!
        ((continuous_id.pow d).continuousAt.tendsto.mul ak.continuousAt.tendsto)
    simpa using lim.norm.mono_left nhdsWithin_le_nhds
  have powers : Tendsto (fun z : ℂ ↦ ‖z‖^M) (𝓝[≠] 0) (𝓝 0) := by
    have cts : Continuous (fun z : ℂ ↦ ‖z‖^M) := by fun_prop
    simpa [zero_pow mpos.ne'] using cts.continuousAt.continuousWithinAt.tendsto (x := (0:ℂ)) (s := {0}ᶜ)
  have sumLim := tendsto_finsetSum (Finset.range m) van
  let H (z : ℂ) := z^M * F z
  have bound : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖H z‖ ≤
      (∑ i ∈ Finset.range m, ‖z‖^M * ‖(p z).coeff i‖) + ‖z‖^M := by
    filter_upwards [root] with z hz
    have cb := (hz.norm_lt_cauchyBound (mon z).ne_zero).le
    have sup : (Finset.range m).sup (fun i ↦ ‖(p z).coeff i‖₊) ≤ ∑ i ∈ Finset.range m, ‖(p z).coeff i‖₊ :=
      Finset.sup_le fun i hi ↦ Finset.single_le_sum (f := fun i ↦ ‖(p z).coeff i‖₊) (fun _ _ ↦ bot_le) hi
    rw [Polynomial.cauchyBound,degree,(mon z).leadingCoeff,nnNorm_one,div_one] at cb
    have cb' : ‖F z‖ ≤ (∑ i ∈ Finset.range m, ‖(p z).coeff i‖) + 1 := by
      simpa only [NNReal.coe_add,NNReal.coe_sum,NNReal.coe_one,coe_nnNorm] using
        (NNReal.coe_le_coe.mpr (cb.trans (add_le_add_left sup 1)))
    change ‖z^M * F z‖ ≤ _
    rw [norm_mul,norm_pow,← Finset.mul_sum]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left cb' (pow_nonneg (norm_nonneg z) M)
  have cont : ContinuousAt H 0 := by
    rw [continuousAt_iff_punctured_nhds,show H 0 = 0 by simp [H,zero_pow mpos.ne']]
    refine squeeze_zero_norm' bound ?_
    simpa using sumLim.add powers
  have an := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.mono fun z hz ↦ ((differentiableAt_id.pow M).mul hz : DifferentiableAt ℂ H z)) cont
  refine ⟨M,?_⟩
  rw [show (fun z : ℂ ↦ (z-0)^M • F z) = H by ext z; simp [H]]
  exact an

/-- A global holomorphic branch of a monic equation over ℂ[j] determines a
weakly holomorphic modular function with meromorphic germs at every cusp. -/
theorem weakForm_of_continuation {P : ℂ[X][X]} (hm : P.Monic) {F : ℍ → ℂ} (hol : MDiff F)
    (eqn : ∀ z : ℍ, (P.map (evalRingHom (analyticJ z))).eval (F z) = 0) :
    ∃ (Γ : Subgroup SL(2,ℤ)) (w : SL(2,ℤ) → ℕ), Γ.FiniteIndex ∧ (∀ g, 0 < w g) ∧
      F ∈ weakForms Γ 0 w := by
  obtain ⟨Γ,fi,inv⟩ := finiteIndex_of_continuation hm hol eqn
  choose w hw period using exists_periodic_slash fi inv
  refine ⟨Γ,w,fi,hw,hol,inv,fun g ↦ ?_⟩
  let v := w g
  have hv : (0 : ℝ) < v := by exact_mod_cast hw g
  let t := F ∣[(0:ℤ)] g
  let G := cuspFunction (v : ℝ) t
  have md : MDiff t := hol.slash 0 _
  have high : ∀ᶠ z : ℂ in comap Complex.im atTop, DifferentiableAt ℂ (t ∘ ofComplex) z :=
    (tendsto_comap.eventually (eventually_gt_atTop 0)).mono fun z hz ↦ (analytic md z hz).differentiableAt
  have diff : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ G z :=
    Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero hv (period g) high
  have jOne : MeromorphicInParameter 1 analyticJ := ⟨fun q ↦ analyticJUnit q / q,
    analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt,fun z ↦ by simpa using analyticJ_eq_unit_div_q z⟩
  obtain ⟨J,jm,jv⟩ := jOne.of_dvd (hw g) (one_dvd _)
  apply meromorphicInParameter_of_cuspFunction (hw g) (period g)
  apply meromorphic_of_monic (p := fun q ↦ P.map (evalRingHom (J q))) diff
      (fun _ ↦ hm.map _) (fun _ ↦ hm.natDegree_map _) (fun i ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    have ne : q ≠ 0 := nq
    let z := ofComplex (Periodic.invQParam v q)
    have pos := Periodic.im_invQParam_pos_of_norm_lt_one hv (mem_ball_zero_iff.mp small) ne
    have qe : Periodic.qParam v z = q := by
      simpa only [z,ofComplex_apply_of_im_pos pos] using Periodic.qParam_right_inv hv.ne' ne
    have jz : analyticJ z = J q := (jv z).trans (congrArg J qe)
    have e : G q = t z := Periodic.cuspFunction_eq_of_ne_zero _ _ ne
    have val := eqn (g • z)
    change (P.map (evalRingHom (J q))).eval (G q) = 0
    rw [e,← jz]
    simpa only [analyticJ_invariant,t,SL_slash_apply,neg_zero,zpow_zero,mul_one] using val
  · simpa only [coeff_map,coe_evalRingHom] using polynomial_eval_meromorphicAt_zero (P.coeff i) jm

/-- Disk convergence of the formal coefficient conjugate already supplies its
finite-index modularity and meromorphic cusp germs. -/
theorem conjugate_of_disk_convergence {K : Type*} [Field K] [CharZero K] (ι σ : K →+* ℂ)
    {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g)
    {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w) {h : ℕ} (hh : 0 < h)
    (a : ℕ → K) (coeff : Expansion h (ι ∘ a) f)
    (converges : ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n : ℕ ↦ σ (a n) * q^n)) :
    ∃ (F : ℍ → ℂ) (Δ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ),
      Δ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F ∈ weakForms Δ 0 v ∧ Expansion h (σ ∘ a) F := by
  let S := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ σ (a n))
  let U (q : ℂ) := ∑' n, σ (a n) * q^n
  have ball : HasFPowerSeriesOnBall U S 0 1 := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      rcases eq_or_ne r 0 with rfl | nr
      · simp
      · lift r to NNReal using hr.ne_top
        let _ : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
        apply FormalMultilinearSeries.le_radius_of_summable
        simpa [S,norm_mul,mul_comm,mul_left_comm,mul_assoc] using (converges (r:ℂ) (by simpa using hr)).norm
    · simp
    · intro q hq
      rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hq
      simpa [S,U,mul_comm] using (converges q hq).hasSum
  let F (z : ℍ) := U (Periodic.qParam h z)
  have pos : (0:ℝ) < h := by exact_mod_cast hh
  have exp : Expansion h (σ ∘ a) F := fun z ↦ (converges _ (Periodic.norm_qParam_lt_one pos z.im_pos)).hasSum
  have hol : MDiff F := by
    apply UpperHalfPlane.mdifferentiable_iff.mpr
    intro z hz
    have inside := Periodic.norm_qParam_lt_one pos hz
    have eb : Periodic.qParam h z ∈ Metric.eball (0:ℂ) 1 := by
      rwa [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff]
    have dq : DifferentiableAt ℂ (Periodic.qParam (h:ℝ)) z := by unfold Periodic.qParam; fun_prop
    apply ((ball.analyticAt_of_mem eb).differentiableAt.comp z dq).differentiableWithinAt.congr
    · intro x hx
      simp [F,ofComplex_apply_of_im_pos hx]
    · simp [F,ofComplex_apply_of_im_pos hz]
  obtain ⟨P,mon,_,_,rel⟩ := WeakOrbit.equation_all_embeddings ι hw hf hh a coeff
  let Q := P.map (mapRingHom σ)
  have point (z : ℍ) : (Q.map (evalRingHom (analyticJ z))).eval (F z) = 0 := by
    have v := LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _) (WeakOrbit.evaluate_j hh z)
      (WeakOrbit.evaluates_fourier exp z) Q
    rw [show LaurentDescent.eval₂vars (WeakOrbit.jAtWidth ℂ h hh) (WeakOrbit.fourier (σ ∘ a)) Q = 0 from rel ℂ σ] at v
    exact v.unique (by simp)
  obtain ⟨Δ,v,fi,posv,form⟩ := weakForm_of_continuation (mon.map _) hol point
  exact ⟨F,Δ,v,fi,posv,form,exp⟩

/-- For weight zero the only remaining conjugate-form input to trace descent is
ordinary convergence of each coefficientwise conjugate throughout the unit disc. -/
theorem congruence_of_conjugate_convergence {K : Type*} [Field K] [NumberField K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ) {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) (a : ℕ → NumberField.RingOfIntegers K)
    (coeff : Expansion h (fun n ↦ ι (a n)) f)
    (converges : ∀ (σ : K →ₐ[ℚ] ℂ) (q : ℂ), ‖q‖ < 1 → Summable (fun n : ℕ ↦ σ (a n) * q^n)) :
    f ∈ congruence 0 := by
  choose F Δ v fi pos form exp using fun σ : K →ₐ[ℚ] ℂ ↦
    conjugate_of_disk_convergence ι.toRingHom σ.toRingHom hw hf hh (fun n ↦ (a n : K)) coeff (converges σ)
  have eq : F ι = f := funext fun z ↦ (exp ι z).unique (coeff z)
  rw [← eq]
  exact numberField_of_embeddings cdt 0 hh a F (fun s ↦ ⟨Δ s,v s,fi s,pos s,form s⟩) exp ι

end OggCES.J0.AlgebraicContinuation
