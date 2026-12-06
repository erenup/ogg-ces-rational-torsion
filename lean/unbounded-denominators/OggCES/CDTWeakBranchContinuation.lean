module
public import OggCES.AnalyticSectionOn
public import OggCES.CDTCommonCusp
public import OggCES.CDTLambdaHolonomy

/-! Finite analytic splittings of the weak orbit equation after pulling back
along the ramified modular lambda parameter. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open J0 J0.CDTLambdaCoordinate J0.TraceCongruence J0.AnalyticRootJets WeakOrbit Metric
  UpperHalfPlane ModularForm Filter Function Polynomial Set
open scoped MatrixGroups Topology Manifold Polynomial

def branchValues (N k : ℕ) (P : ℂ[X][X]) (v : ℂ) : Set ℂ :=
  if v=0 then {0} else (fun y ↦ (v^N)^k*y) ''
    {y | (P.map (evalRingHom (legendreJ (16*v^N)))).IsRoot y}

private theorem values_over_upper {Γ : Subgroup SL(2,ℤ)} [Fintype (SL(2,ℤ) ⧸ Γ)]
    {f : ℍ → ℂ} {P : ℂ[X][X]}
    (factors : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) {N k : ℕ}
    {v : ℂ} (vn : v ≠ 0) (z : ℍ) (hz : lambda z = 16*v^N) :
    range (fun i ↦ (v^N)^k * branch Γ f i z) = branchValues N k P v := by
  rw [branchValues,ite_eq_right vn,← hz,legendreJ_lambda,factors]
  have eqn : {y | (∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))).IsRoot y} =
      range (fun i ↦ branch Γ f i z) := by
    ext y
    simp only [Set.mem_ofPred_eq,IsRoot,eval_prod,eval_sub,eval_X,eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ,true_and,sub_eq_zero,Set.mem_range]
    exact exists_congr fun _ ↦ eq_comm
  rw [eqn,← range_comp]
  rfl

private theorem lambda_inverse {b : ℂ} (b0 : b ≠ 0) (b1 : b ≠ 1) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L b ∧ 0<(L b).im ∧
      ∀ᶠ t in 𝓝 b, lambda (ofComplex (L t)) = t := by
  obtain ⟨z,eqn⟩ : b ∈ range lambda := range_lambda ▸ ⟨b0,b1⟩
  let J := lambda ∘ ofComplex
  have a : AnalyticAt ℂ J (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp holomorphic_lambda).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have nz := deriv_lambda_ne_zero z
  let L := a.hasStrictDerivAt.localInverse _ _ _ nz
  have anchor : J (z:ℂ) = b := by simpa [J] using eqn
  have base : L b = z := by
    have t : L ∘ J =ᶠ[𝓝 (z:ℂ)] id := a.hasStrictDerivAt.eventually_left_inverse nz
    simpa only [comp_apply,anchor,id_eq] using t.self_of_nhds
  refine ⟨L,anchor ▸ a.analyticAt_localInverse nz,by rw [base]; exact z.im_pos,?_⟩
  change ∀ᶠ t in 𝓝 b, J (L t) = t
  simpa only [anchor] using (HasStrictDerivAt.eventually_right_inverse (f := J) (a := (z:ℂ)) a.hasStrictDerivAt nz)

private theorem branch_slash {Γ : Subgroup SL(2,ℤ)} {f : ℍ → ℂ} (i : SL(2,ℤ) ⧸ Γ) :
    branch Γ f i = f ∣[(0:ℤ)] i.out⁻¹ := by ext z; simp [branch,SL_slash_apply]

theorem branches_away_from_zero {Γ : Subgroup SL(2,ℤ)} [Fintype (SL(2,ℤ) ⧸ Γ)]
    {f : ℍ → ℂ} (hol : MDiff f) {P : ℂ[X][X]}
    (factors : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) {N k : ℕ} :
    HasLocalBranches (branchValues N k P) {v | v ≠ 0 ∧ 16*v^N ≠ 1} := by
  intro v hv
  obtain ⟨vn,v1⟩ := hv
  let p (x : ℂ) := 16*x^N
  obtain ⟨L,an,pos,inv⟩ := lambda_inverse (mul_ne_zero (by norm_num) (pow_ne_zero N vn)) v1
  have ap : AnalyticAt ℂ p v := analyticAt_const.mul (analyticAt_id.pow N)
  have lift : AnalyticAt ℂ (L ∘ p) v := an.comp (f := p) ap
  have each (i : SL(2,ℤ) ⧸ Γ) : AnalyticAt ℂ (branch Γ f i ∘ ofComplex) (L (p v)) := by
    rw [branch_slash]
    exact (UpperHalfPlane.mdifferentiable_iff.mp (hol.slash 0 _)).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds pos)
  refine ⟨SL(2,ℤ) ⧸ Γ,inferInstance,fun i x ↦ (x^N)^k*branch Γ f i (ofComplex (L (p x))),
    fun i ↦ ((analyticAt_id.pow N).pow k).mul ((each i).comp (f := L ∘ p) lift),?_⟩
  filter_upwards [ap.continuousAt.tendsto.eventually inv,eventually_ne_nhds vn] with x eqn xn
  exact values_over_upper factors xn _ eqn

def clearedCusp {Γ : Subgroup SL(2,ℤ)} (N k : ℕ) (f : ℍ → ℂ) (i : SL(2,ℤ) ⧸ Γ) (q : ℂ) :=
  (coordinate (q^N))^k * cuspFunction (2*N:ℕ) (branch Γ f i) q

theorem clearedCusp_at_qParam {Γ : Subgroup SL(2,ℤ)} {N : ℕ} (hn : 0<N)
    (width : cuspWidth Γ ∣ 2*N) {f : ℍ → ℂ} (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g=f)
    (k : ℕ) (i : SL(2,ℤ) ⧸ Γ) (z : ℍ) :
    clearedCusp N k f i (Periodic.qParam (2*N:ℕ) z) =
      (coordinate (Periodic.qParam 2 z))^k * branch Γ f i z := by
  have hp := orbit_period_of_width width inv i.out⁻¹
  have hr : ((2*N:ℕ):ℝ) ≠ 0 := by positivity
  unfold clearedCusp
  rw [qParam_power_at_width (by decide) hn,branch_slash,eq_cuspFunction z hr hp]
  norm_num

/-- One power clears every cusp in the finite orbit; any larger power still
works and makes all branches vanish at the filled cusp. -/
theorem clearedCusp_analytic {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {N : ℕ} (hn : 0<N) (width : cuspWidth Γ ∣ 2*N)
    {w : SL(2,ℤ) → ℕ} (wp : ∀ g, 0<w g) {f : ℍ → ℂ} (good : f ∈ weakForms Γ 0 w) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ i : SL(2,ℤ) ⧸ Γ,
      AnalyticOnNhd ℂ (clearedCusp N k f i) (ball 0 1) ∧ clearedCusp N k f i 0=0 := by
  classical
  let := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  have np := Nat.mul_pos (by decide : 0<2) hn
  let B (i : SL(2,ℤ) ⧸ Γ) := cuspFunction (2*N:ℕ) (branch Γ f i)
  have mer (i) : MeromorphicAt (B i) 0 := by
    dsimp only [B]
    rw [branch_slash]
    exact WeakOrbit.cusp_meromorphic np (weak_branch_common_width np width wp good i.out⁻¹)
  choose M aM using mer
  let K := 1 + ∑ i, M i
  refine ⟨K,fun k hk i ↦ ?_⟩
  have ml : M i < k := lt_of_lt_of_le (Nat.lt_one_add_iff.mpr
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (M j)) (Finset.mem_univ i))) hk
  have diff : 0 < N*k-M i := Nat.sub_pos_of_lt (ml.trans_le (Nat.le_mul_of_pos_left k hn))
  have add : N*k-M i+M i=N*k := Nat.sub_add_cancel (by omega)
  have am : AnalyticAt ℂ (fun q : ℂ ↦ q^(M i)*B i q) 0 := by simpa using aM i
  have eta : AnalyticAt ℂ (fun q : ℂ ↦ etaUnitAtZero 4 exponents (q^N)) 0 :=
    (show AnalyticAt ℂ (etaUnitAtZero 4 exponents) ((0:ℂ)^N) by
      rw [zero_pow hn.ne']; exact analyticAt_etaUnitAtZero ..).comp (f := fun q : ℂ ↦ q^N) (analyticAt_id.pow N)
  have eqn : clearedCusp N k f i = fun q : ℂ ↦
      (q^(N*k-M i) * (q^(M i)*B i q)) * (etaUnitAtZero 4 exponents (q^N))^k := by
    funext q
    simp only [clearedCusp,coordinate,mul_pow,← pow_mul,← mul_assoc,← pow_add,add,B]
    ring
  have center : AnalyticAt ℂ (clearedCusp N k f i) 0 := by
    rw [eqn]; exact ((analyticAt_id.pow _).mul am).mul (eta.pow k)
  refine ⟨fun q hq ↦ ?_,by simp [eqn,zero_pow diff.ne']⟩
  by_cases q0 : q=0
  · exact q0 ▸ center
  have per := orbit_period_of_width width good.2.1 i.out⁻¹
  have hr : ((2*N:ℕ):ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have bd : DifferentiableOn ℂ (B i) (ball 0 1 ∩ {0}ᶜ) := by
    intro t ht
    obtain ⟨z,hz⟩ := exists_qParam_eq np (mem_ball_zero_iff.mp ht.1) ht.2
    dsimp only [B]; rw [branch_slash,← hz]
    exact (per.differentiableAt_cuspFunction hr (UpperHalfPlane.mdifferentiableAt_iff.mp
      ((good.1.slash 0 _) z))).differentiableWithinAt
  have ba := bd.analyticAt ((isOpen_ball.inter isClosed_singleton.isOpen_compl).mem_nhds ⟨hq,q0⟩)
  have inside : q^N ∈ ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) hn.ne')
  have ca : AnalyticAt ℂ coordinate (q^N) := by
    have eqc : coordinate = fun z ↦ lambdaDisc z / 16 := by ext z; simp [lambdaDisc]
    rw [eqc]
    exact (lambdaDisc_analytic _ inside).div_const
  exact ((ca.comp (f := fun t : ℂ ↦ t^N) (analyticAt_id.pow N)).pow k).mul ba

/-- The full specialized orbit is already visible at one point of the
Fourier parameter disk. This includes q=0 after the cusp poles are cleared. -/
theorem cusp_parameter_values {Γ : Subgroup SL(2,ℤ)} [Fintype (SL(2,ℤ) ⧸ Γ)]
    {f : ℍ → ℂ} (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g=f) {P : ℂ[X][X]}
    (factors : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) {N k : ℕ} (hn : 0<N)
    (width : cuspWidth Γ ∣ 2*N) (van : ∀ i : SL(2,ℤ) ⧸ Γ, clearedCusp N k f i 0=0)
    {q v : ℂ} (hq : q ∈ ball 0 1) (coord : coordinate (q^N) = v^N) :
    range (fun i : SL(2,ℤ) ⧸ Γ ↦ clearedCusp N k f i q) = branchValues N k P v := by
  by_cases q0 : q=0
  · subst q
    have v0 : v=0 := by
      apply eq_zero_of_pow_eq_zero (n := N)
      simpa [zero_pow hn.ne'] using coord.symm
    simp [v0,branchValues,van]
  obtain ⟨z,hz⟩ := exists_qParam_eq (Nat.mul_pos (by decide : 0<2) hn) (mem_ball_zero_iff.mp hq) q0
  have eqp : Periodic.qParam 2 z=q^N := by
    simpa only [hz,Nat.cast_ofNat] using (qParam_power_at_width (a := 2) (by decide) hn z).symm
  have lam : lambda z = 16*v^N := by
    rw [← lambdaDisc_qParam,lambdaDisc,eqp,coord]
  have vn : v ≠ 0 := fun h ↦ (lambda_ne_zero z) (by simpa [h,zero_pow hn.ne'] using lam)
  rw [← values_over_upper (k := k) factors vn z lam]
  apply congrArg range
  funext i
  rw [← hz,clearedCusp_at_qParam hn width inv,eqp,coord]

theorem branches_at_filled_cusp {Γ : Subgroup SL(2,ℤ)} [Fintype (SL(2,ℤ) ⧸ Γ)]
    {f : ℍ → ℂ} (hol : MDiff f) (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g=f) {P : ℂ[X][X]}
    (factors : ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) =
      ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z))) {N k : ℕ} (hn : 0<N)
    (width : cuspWidth Γ ∣ 2*N) (reg : ∀ i : SL(2,ℤ) ⧸ Γ,
      AnalyticAt ℂ (clearedCusp N k f i) 0 ∧ clearedCusp N k f i 0=0) :
    HasLocalBranches (branchValues N k P) {v | 16*v^N ≠ 1} := by
  intro v hv
  by_cases vn : v=0
  · subst v
    obtain ⟨U,u0,au,du,p,_⟩ := normalized_disk_coordinate hn
    have a := au 0 (mem_ball_self one_pos)
    have nz : deriv U 0 ≠ 0 := du ▸ one_ne_zero
    let L := a.hasStrictDerivAt.localInverse _ _ _ nz
    have an : AnalyticAt ℂ L 0 := by simpa [L,u0] using a.analyticAt_localInverse nz
    have left : L ∘ U =ᶠ[𝓝 0] id := a.hasStrictDerivAt.eventually_left_inverse nz
    have l0 : L 0=0 := by simpa [u0] using left.self_of_nhds
    have right : ∀ᶠ x in 𝓝 (0:ℂ), U (L x)=x := by
      simpa only [u0] using (HasStrictDerivAt.eventually_right_inverse (f := U) (a := 0) a.hasStrictDerivAt nz)
    have ltend : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [l0] using an.continuousAt.tendsto
    refine ⟨SL(2,ℤ) ⧸ Γ,inferInstance,fun i ↦ clearedCusp N k f i ∘ L,fun i ↦
      (show AnalyticAt ℂ (clearedCusp N k f i) (L 0) by rw [l0]; exact (reg i).1).comp an,?_⟩
    filter_upwards [right,ltend (ball_mem_nhds _ one_pos)] with v eqn small
    exact cusp_parameter_values inv factors hn width (fun i ↦ (reg i).2) small
      (by rw [← p,eqn])
  · exact branches_away_from_zero hol factors _ ⟨vn,hv⟩

end OggCES.CDT
