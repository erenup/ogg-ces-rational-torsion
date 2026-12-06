import OggCES.RootCDTAssembly

/-! Integer-coefficient CDT for the single radical with rational radicand.
The complex leading scalar is removed before invoking the integer theorem. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup
open scoped Topology Manifold MatrixGroups NumberField Polynomial

/-- One nonzero complex scalar makes every coefficient an ordinary integer. -/
def ScaledIntegral (V : PowerSeries ℂ) : Prop :=
  ∃ (c : ℂ) (I : PowerSeries ℤ), c ≠ 0 ∧ C c * V = map (Int.castRingHom ℂ) I

theorem ScaledIntegral.mul_int {S : PowerSeries ℂ} (hs : ScaledIntegral S) (I : PowerSeries ℤ) :
    ScaledIntegral (map (Int.castRingHom ℂ) I * S) := by
  obtain ⟨c,J,hc,hJ⟩ := hs
  exact ⟨c,I*J,hc,by rw [map_mul,← hJ]; ring⟩

theorem ScaledIntegral.mul_scalar {S : PowerSeries ℂ} (hs : ScaledIntegral S) {a : ℂ} (na : a ≠ 0) :
    ScaledIntegral (C a * S) := by
  obtain ⟨c,J,hc,hJ⟩ := hs
  refine ⟨c/a,J,div_ne_zero hc na,?_⟩
  rwa [← mul_assoc,← map_mul,div_mul_cancel₀ c na]

/-- An integer Fourier criterion can be applied to a class of forms stable
under scalar normalization and multiplication by the discriminant. -/
structure IntegralClearingCriterion where
  allows : ℤ → (ℍ → ℂ) → Prop
  scale {k f} (c : ℂ) : allows k f → allows k (c • f)
  delta {k f} (m : ℕ) : allows k f → allows ((m:ℤ)*12+k) (discriminant^m*f)
  criterion (Γ : Subgroup SL(2,ℤ)) : Γ.FiniteIndex → ∀ (k : ℤ) (w : SL(2,ℤ) → ℕ),
    (∀ g, 0<w g) → ∀ f∈weakForms Γ k w, ∀ (h : ℕ), 0<h → ∀ a : ℕ → ℤ,
      Expansion h (fun i ↦ (a i : ℂ)) f → allows k f → f∈congruence k

def IntegralClearingCriterion.ofIntegerCDT (cdt : IntegerCDT) : IntegralClearingCriterion where
  allows _ _ := True
  scale _ _ := trivial
  delta _ _ := trivial
  criterion Γ fi k w hw f hf h hh a ex _ := cdt Γ fi k w hw f hf h hh a ex

theorem IntegralClearingCriterion.of_scaled_taylor (crit : IntegralClearingCriterion)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (per : Periodic (F ∘ ofComplex) (w:ℝ)) (bdd : IsBoundedAtImInfty F)
    (bound : ScaledIntegral (taylorAtZero (cuspFunction w F))) (ok : crit.allows k F) : F ∈ congruence k := by
  obtain ⟨c,I,hc,hI⟩ := bound
  have qeq : taylorAtZero (cuspFunction w F) = qExpansion w F := by ext; simp [taylorAtZero,qExpansion_coeff]
  rw [qeq] at hI
  have he (n : ℕ) : (I.coeff n : ℂ) = c*(qExpansion w F).coeff n := by
    simpa only [coeff_C_mul,coeff_map,Int.coe_castRingHom] using (congrArg (coeff n) hI).symm
  have hg := crit.criterion Γ fi k periods pos (c • F) ((weakForms Γ k periods).smul_mem c wf)
    w hw (fun n ↦ I.coeff n) (fun z ↦ by
      simp only [he,mul_assoc,Pi.smul_apply,smul_eq_mul]
      exact ((expansion_of_qExpansion hw per wf.1 bdd) z).mul_left c) (crit.scale _ ok)
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using (congruence k).smul_mem c⁻¹ hg

theorem congruence_of_scaled_taylor (cdt : IntegerCDT)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (per : Periodic (F ∘ ofComplex) (w:ℝ)) (bdd : IsBoundedAtImInfty F)
    (bound : ScaledIntegral (taylorAtZero (cuspFunction w F))) : F ∈ congruence k :=
  (IntegralClearingCriterion.ofIntegerCDT cdt).of_scaled_taylor fi pos wf hw per bdd bound trivial

set_option maxHeartbeats 1000000 in
/-- A finite principal part and a single leading scalar are allowed in the
integer version of CDT. Multiplication by a power of Δ removes that part. -/
theorem IntegralClearingCriterion.of_scaled_laurent (crit : IntegralClearingCriterion)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (per : Periodic (F ∘ ofComplex) (w:ℝ))
    (t : ℤ) (H : ℂ → ℂ) (hol : AnalyticAt ℂ H 0) (bound : ScaledIntegral (taylorAtZero H))
    (germ : cuspFunction w F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * H q) (ok : crit.allows k F) : F ∈ congruence k := by
  let m := (-t).toNat
  let s := ((w:ℤ)*m+t).toNat
  have shift : (s:ℤ) = (w:ℤ)*m+t := by
    apply Int.toNat_of_nonneg
    have a : (m:ℤ) ≥ -t := Int.self_le_toNat _
    have b : (1:ℤ) ≤ w := by exact_mod_cast hw
    have h := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg m : (0:ℤ) ≤ m)
    linarith
  let G := discriminant^m * F
  let Z := id^s * (deltaUnit w)^m * H
  obtain ⟨ha,S,hS⟩ := unit_integral hw
  have hZ : AnalyticAt ℂ Z 0 := ((analyticAt_id.pow s).mul (ha.pow m)).mul hol
  have wk := weak_mul_delta pos wf m
  have wr : 0 < (w:ℝ) := by exact_mod_cast hw
  have pd : Periodic (discriminant ∘ ofComplex) (1:ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant (by simp)
  have pdw : Periodic (discriminant ∘ ofComplex) (w:ℝ) := by simpa using pd.nat_mul w
  have pg : Periodic (G ∘ ofComplex) (w:ℝ) := fun v ↦ congrArg₂ (·*·)
    (congrArg (·^m) (pdw v)) (per v)
  have cg : cuspFunction w G =ᶠ[𝓝[≠] 0] Z := by
    filter_upwards [self_mem_nhdsWithin,germ,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)]
      with q nq eqn small
    have nq' : q ≠ 0 := nq
    let z := ofComplex (Periodic.invQParam w q)
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one wr (mem_ball_zero_iff.mp small) nq'
    have coord : Periodic.qParam w z = q := by simpa [z,ofComplex_apply_of_im_pos hz] using Periodic.qParam_right_inv wr.ne' nq'
    have val : F z = q^t * H q := by simpa only [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ nq',comp_apply] using eqn
    rw [cuspFunction,Periodic.cuspFunction_eq_of_nonzero _ _ nq']
    change (discriminant z)^m * F z = q^s * (deltaUnit w q)^m * H q
    have pw : (q^w)^m * q^t = q^s := by rw [← pow_mul,← zpow_natCast,← zpow_add₀ nq',Nat.cast_mul,← shift,zpow_natCast]
    rw [delta_value hw z,coord,mul_pow,val,← pw]
    ring
  have tq := (Periodic.qParam_tendsto wr).comp tendsto_coe_atImInfty
  have tq' : Tendsto (fun z : ℍ ↦ Periodic.qParam w z) atImInfty (𝓝[≠] (0:ℂ)) :=
    tq
  have hl : Tendsto G atImInfty (𝓝 (Z 0)) := (hZ.continuousAt.tendsto.comp (tq.mono_right nhdsWithin_le_nhds)).congr'
    ((tq'.eventually cg).mono fun z hz ↦ hz.symm.trans (eq_cuspFunction z wr.ne' pg))
  have bdd : IsBoundedAtImInfty G := hl.isBigO_one ℝ
  have at0 := analyticAt_cuspFunction_zero wr pg wk.1 bdd
  have tc := taylorAtZero_congr ((at0.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hZ.meromorphicNFAt).mp cg)
  have bZ : ScaledIntegral (taylorAtZero Z) := by
    rw [show taylorAtZero Z = _ from taylorAtZero_mul ((analyticAt_id.pow s).mul (ha.pow m)) hol,
      taylorAtZero_mul (analyticAt_id.pow s) (ha.pow m),RootExpansion.taylorAtZero_pow analyticAt_id,
      RootExpansion.taylorAtZero_pow ha,taylor_id,hS]
    have eqn : PowerSeries.map (Int.castRingHom ℂ) ((X : PowerSeries ℤ)^s * S^m) =
        X^s * (PowerSeries.map (Int.castRingHom ℂ) S)^m := by rw [map_mul,map_pow,map_pow,map_X]
    rw [← eqn]
    exact bound.mul_int _
  have congr := crit.of_scaled_taylor fi pos wk hw pg bdd (tc ▸ bZ) (crit.delta m ok)
  obtain ⟨L,hL,inv⟩ := congr
  refine ⟨L,hL,fun g hg ↦ ?_⟩
  have eqn := inv g hg
  rw [mul_slash_SL2,delta_slash] at eqn
  funext z
  exact mul_left_cancel₀ (pow_ne_zero m (discriminant_ne_zero z)) (congrFun eqn z)

theorem congruence_of_scaled_laurent (cdt : IntegerCDT)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (per : Periodic (F ∘ ofComplex) (w:ℝ))
    (t : ℤ) (H : ℂ → ℂ) (hol : AnalyticAt ℂ H 0) (bound : ScaledIntegral (taylorAtZero H))
    (germ : cuspFunction w F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * H q) : F ∈ congruence k :=
  (IntegralClearingCriterion.ofIntegerCDT cdt).of_scaled_laurent fi pos wf hw per t H hol bound germ trivial

/-- From the rational arithmetic bound, after expanding to the selected
positive cusp width, the denominator is a single ordinary integer. -/
theorem scaled_of_rational_bound {S : PowerSeries ℚ} {M w : ℕ} (hM : 0 < M) (hw : w ≠ 0)
    (W : PowerSeries (𝓞 ℚ)) (hW : map (algebraMap (𝓞 ℚ) ℚ) W = M • S) :
    ScaledIntegral (expand w hw (map (Rat.castHom ℂ) S)) := by
  let I := map Rat.ringOfIntegersEquiv.toRingHom W
  have inc : map (Int.castRingHom ℂ) I = map (Rat.castHom ℂ) (map (algebraMap (𝓞 ℚ) ℚ) W) := by
    ext n
    simp only [I,coeff_map,Int.coe_castRingHom,Rat.coe_castHom]
    exact_mod_cast Rat.ringOfIntegersEquiv_apply_coe (W.coeff n)
  refine ⟨(M:ℂ),expand w hw I,Nat.cast_ne_zero.mpr hM.ne',?_⟩
  rw [map_expand,inc,hW,map_nsmul,map_nsmul,nsmul_eq_mul, map_natCast]

private theorem cleared_scaled_cdt (crit : IntegralClearingCriterion)
    {n : ℕ} {base : ℂ → ℂ} (R : CuspRoot n base) {m : ℕ} (hm : 0 < m) {k : ℤ}
    (d : ModularForm (Gamma m) k) (per : Periodic (d ∘ ofComplex) (1:ℝ)) (dn : ∃ z : ℍ, d z ≠ 0)
    {S : PowerSeries ℂ} (ds : taylorAtZero (cuspFunction R.width d) = S) {t : ℤ} {c : ℂ} {U : ℂ → ℂ}
    (ha : AnalyticAt ℂ U 0) (values : R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t * c * U q)
    (B : ScaledIntegral (C c * (S * taylorAtZero U))) {F : ℍ → ℂ} (hol : MDiff F)
    (prod : ∀ z : ℍ, F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)] (d ∘ ofComplex)*R.root) (ok : crit.allows k F) :
    IsCongruenceMeromorphicFunction fun z : ℍ ↦ R.root z := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have inv (g) (hg : g ∈ R.group) : (fun v : ℍ ↦ R.root v) ∣[(0:ℤ)] g = fun v : ℍ ↦ R.root v := by
    funext z
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using R.invariant g hg z
  have prod' (z : ℍ) : F ∘ ofComplex =ᶠ[𝓝[≠] (z:ℂ)]
        (d ∘ ofComplex) * ((fun v : ℍ ↦ R.root v) ∘ ofComplex) := by
    filter_upwards [prod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t e ht
    simpa [ofComplex_apply_of_im_pos ht] using e
  obtain ⟨periods,pp,wd⟩ := exists_weakForms_of_modularForm d
  have dc : (d : ℍ → ℂ) ∈ congruence k := ⟨m,hm,fun g hg ↦ d.slash_action_eq' _ ⟨g,hg,rfl⟩⟩
  obtain ⟨ff,periods',pp',wf⟩ := weakForms_of_cleared_germs R.finiteIndex hm inv
    (fun g hg ↦ d.slash_action_eq' _ ⟨g,hg,rfl⟩) R.cusps
    (fun g ↦ ⟨periods g,pp g,wd.2.2 g⟩) hol prod'
  have dp : Periodic (d ∘ ofComplex) (R.width:ℝ) := by simpa using per.nat_mul R.width
  let D := cuspFunction (R.width:ℝ) d
  have wr : 0 < (R.width:ℝ) := by exact_mod_cast R.width_pos
  have da : AnalyticAt ℂ D 0 := analyticAt_cuspFunction_zero wr dp d.holo' (ModularFormClass.bdd_at_infty d)
  have same := cusp_of_interior hol R.width_pos (da.meromorphicAt.mul R.meromorphic_germ) (fun z ↦ by
    filter_upwards [prod' z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u eqn hu
    let v : ℍ := ⟨u,hu⟩
    change F (ofComplex u) = D (Periodic.qParam R.width u) * R.germ (Periodic.qParam R.width u)
    rw [← R.at_infinity v,show D (Periodic.qParam R.width u) = d v from eq_cuspFunction v wr.ne' dp]
    simpa [ofComplex_apply_of_im_pos hu] using eqn)
  let H := (fun _ : ℂ ↦ c) * (D*U)
  have hH : AnalyticAt ℂ H 0 := analyticAt_const.mul (da.mul ha)
  have coef : ScaledIntegral (taylorAtZero H) := by
    simpa only [H,taylorAtZero_mul (analyticAt_const (v := c)) (da.mul ha),taylor_const,taylorAtZero_mul da ha,ds,D] using B
  have eg : cuspFunction R.width F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * H q := by
    filter_upwards [same,values] with q e v
    change cuspFunction R.width F q = D q * R.germ q at e
    change _ = q^t * (c*(D q*U q))
    rw [e,v]; ring
  have cong := crit.of_scaled_laurent ff pp' wf R.width_pos (cleared_period R k dp hol prod') t H hH coef eg ok
  refine ⟨RootCongruence.cancel_clearing R.normal d.holo' dn dc cong prod,fun z ↦ ?_,R.cusps⟩
  apply (R.normal.meromorphicOn (z:ℂ) z.im_pos).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t ht
  simp [ofComplex_apply_of_im_pos ht]

/-- An integral clearing of the Fourier expansion makes the meromorphic root
a congruence function. -/
alias IntegralClearingCriterion.congruence_of_cleared_root := cleared_scaled_cdt

/-- The normalized analytic unit of any chosen single radical is the
width expansion of the rational formal ℓ-th root. -/
theorem plain_cusp_series_of_pos {N ℓ : ℕ} (pos : 0 < ℓ) (hn : 0 < N)
    (G : PowerSeries ℚ) (g₀ : constantCoeff G = 1) {F U : ℂ → ℂ} (R : CuspRoot ℓ F)
    {A B : ℂ[X][X]} {b : ℤ} {c : ℚ} (nc : c ≠ 0)
    (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1) (series : taylorAtZero U = map (Rat.castHom ℂ) G)
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q) :
    ∃ (S : (PowerSeries ℚ)ˣ) (t : ℤ) (d : ℂ) (V : ℂ → ℂ),
      constantCoeff S.val = 1 ∧ S.val^ℓ = G ∧ d ≠ 0 ∧ IsAlgebraic ℚ d ∧
      AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ (R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*d*V q) ∧
      taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' S.val) := by
  obtain ⟨S,s₀,sp⟩ := LocalRoot.exists_root_of_isUnit ℓ pos
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne' : (ℓ:ℚ) ≠ 0)) G g₀
  let w := R.width
  have hw := R.width_pos
  obtain ⟨an,bn⟩ := plane_nonzero hn repr nc hu u₀ cusp
  have reg := (regular_near_width hn hw (r := 1) one_pos repr an bn).mono (fun _ h ↦ h.1)
  have eqn := (cusp_pow_of_regular hw R.normal R.power R.at_infinity reg).trans
    (plane_cusp_at_width hn nc repr cusp hw (r := 1) one_pos).1
  let Y := fun q : ℂ ↦ U (q^w)
  have hY : AnalyticAt ℂ Y 0 := hu.comp_of_eq (f := fun q : ℂ ↦ q^w) (analyticAt_id.pow w) (by simp [w,hw.ne'])
  have y₀ : Y 0 = 1 := by simp [Y,w,hw.ne',u₀]
  have yseries : map (Rat.castHom ℂ) (expand w hw.ne' G) = taylorAtZero Y := by
    rw [taylor_at_power hu hw.ne',series,map_expand]
  obtain ⟨t,d,V,T,_,dp,hv,v₀,rv,tV,tp⟩ := RootExpansion.root_laurent (Rat.castHom ℂ) pos
    R.meromorphic_germ hY y₀ ((w:ℤ)*b) c nc _ yseries eqn
  have d0 : d ≠ 0 := fun h ↦ (Rat.cast_ne_zero.mpr nc : (c:ℂ) ≠ 0) (by simpa [h,pos.ne'] using dp.symm)
  have td : T = expand w hw.ne' S := by
    have t₀ : constantCoeff T = 1 := by
      apply (Rat.castHom ℂ).injective
      change constantCoeff (map (Rat.castHom ℂ) T) = Rat.castHom ℂ 1
      rw [tV,← coeff_zero_eq_constantCoeff_apply]; simp [taylorAtZero,v₀]
    exact RootDenominators.eq_of_pow_of_constant pos (by simp [s₀,t₀]) (by simp [s₀]) (by rw [tp,← map_pow,sp])
  exact ⟨S,t,d,V,s₀,sp,d0,IsAlgebraic.of_pow pos (dp ▸ isAlgebraic_algebraMap (x := c)),hv,v₀,rv,td ▸ tV.symm⟩

/-- Prime-degree specialization of the rational cusp expansion. -/
theorem plain_cusp_series {N ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < N)
    (G : PowerSeries ℚ) (g₀ : constantCoeff G = 1) {F U : ℂ → ℂ} (R : CuspRoot ℓ F)
    {A B : ℂ[X][X]} {b : ℤ} {c : ℚ} (nc : c ≠ 0)
    (hu : AnalyticAt ℂ U 0) (u₀ : U 0 = 1) (series : taylorAtZero U = map (Rat.castHom ℂ) G)
    (repr : ∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z)
    (cusp : (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q) :
    ∃ (S : (PowerSeries ℚ)ˣ) (t : ℤ) (d : ℂ) (V : ℂ → ℂ),
      constantCoeff S.val = 1 ∧ S.val^ℓ = G ∧ d ≠ 0 ∧ IsAlgebraic ℚ d ∧
      AnalyticAt ℂ V 0 ∧ V 0 = 1 ∧ (R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*d*V q) ∧
      taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' S.val) :=
  plain_cusp_series_of_pos (Fact.out : ℓ.Prime).pos hn G g₀ R nc hu u₀ series repr cusp

/-- The zero-pattern criterion for any chosen analytic radical with its rational cusp data. -/
theorem single_equation_at_cusp_of_criterion (crit : IntegralClearingCriterion) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (pattern : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G) {F : ℂ → ℂ}
    (mer : MeromorphicOn F {z | 0 < z.im})
    (atPoint : ∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
      DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    (R : CuspRoot ℓ F) (other : LargePrime.AnalyticRoot ℓ (LargePrime.quotientOfTranslate r F))
    (S : (PowerSeries ℚ)ˣ) (s₀ : constantCoeff S.val = 1) (sp : S.val^ℓ = G)
    (t : ℤ) (d : ℂ) (d0 : d ≠ 0) (da : IsAlgebraic ℚ d) (V : ℂ → ℂ)
    (hv : AnalyticAt ℂ V 0) (v₀ : V 0 = 1) (rv : R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*d*V q)
    (tV : taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' S.val))
    (applies : ∀ (P : ℤ[X]) (H : ℂ → ℂ), AnalyticOnNhd ℂ H {z | 0<z.im} →
      (∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] (PoleClearing.clearingForm P ∘ ofComplex)*R.root) →
      crit.allows ((P.natDegree:ℤ)*12) (fun z : ℍ ↦ H z)) : R.fieldEquation := by
  let pos := (Fact.out : ℓ.Prime).pos
  obtain ⟨Z,nZ,hZ⟩ := other
  let w := R.width
  have hw := R.width_pos
  have nn : FourierDivisor.function hn.ne' x ≠ 0 := fun e ↦ nx ((JFourier.asLaurent ℚ).injective
    ((congrArg Subtype.val e).trans (map_zero _).symm))
  obtain ⟨P₀,p₀,clear⟩ := ComplexFourier.holomorphic_root_clearings hn _ nn F mer atPoint pos
    R.root Z R.normal.meromorphicOn nZ.meromorphicOn R.power (fun v ↦ hZ v v.im_pos)
  have sp' : (S : PowerSeries ℚ)^ℓ = map (Rat.castHom ℚ) G := by simpa using sp
  have wild := (EulerRoot.padic_root_iff_pattern_zero ℓ _ (Weierstrass.constant_unitPart _)).mpr pattern
  obtain ⟨P,pn,pd,M,hM,W,hW⟩ := bounded_single_branch (K := ℚ) hn.ne' x nx divisor P₀ p₀ G hG (S : PowerSeries ℚ) s₀ sp' wild
  let I := PoleClearing.integralClearingForm P
  let D := expand w hw.ne' (map (Int.castRingHom ℂ) I)
  have normalized : ScaledIntegral (D * taylorAtZero V) := by
    have integrals : map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) I) = map (Int.castRingHom ℂ) I := by
      ext i; simp
    have bdd := scaled_of_rational_bound hM hw.ne' W hW
    rw [tV,map_expand]
    simpa only [map_mul,integrals,D,I] using bdd
  obtain ⟨H,hh,hprod⟩ := (clear P pn pd).1
  let form := RationalTranslation.fullFormAt (PoleClearing.clearingForm P) 1
  have modular := cleared_scaled_cdt crit R one_pos form
    (SlashInvariantFormClass.periodic_comp_ofComplex (PoleClearing.clearingForm P) (by simp))
    (RootCongruence.clearingForm_nonzero pn) (clearing_taylor_at_width P hw) hv rv (normalized.mul_scalar d0)
    (F := fun z : ℍ ↦ H z) (fun z ↦ (hh z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z))
    (fun z ↦ by
      filter_upwards [hprod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u e hu
      change H (ofComplex u) = ((PoleClearing.clearingForm P ∘ ofComplex)*R.root) u
      simpa only [ofComplex_apply_of_im_pos hu] using e) (applies P H hh hprod)
  have coeffs (i : ℕ) : IsAlgebraic ℚ (d*(taylorAtZero V).coeff i) := by
    rw [tV,coeff_map]
    exact isAlgebraic_iff_isIntegral.mpr (da.isIntegral.mul (isIntegral_algebraMap (x := (expand w hw.ne' S.val).coeff i)))
  let L := laurent t d (taylorAtZero V)
  have rep : Represents w (fun z : ℍ ↦ R.root z) L := ⟨R.germ,V,t,d,R.at_infinity,hv,v₀,rv,coeffs,rfl⟩
  exact R.inField_equation ⟨modular,⟨L,Subfield.subset_closure ⟨_,modular,rep⟩⟩,rep⟩

theorem single_equation_at_cusp (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (pattern : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G) {F : ℂ → ℂ}
    (mer : MeromorphicOn F {z | 0 < z.im})
    (atPoint : ∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
      DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos))
    (R : CuspRoot ℓ F) (other : LargePrime.AnalyticRoot ℓ (LargePrime.quotientOfTranslate r F))
    (S : (PowerSeries ℚ)ˣ) (s₀ : constantCoeff S.val = 1) (sp : S.val^ℓ = G)
    (t : ℤ) (d : ℂ) (d0 : d ≠ 0) (da : IsAlgebraic ℚ d) (V : ℂ → ℂ)
    (hv : AnalyticAt ℂ V 0) (v₀ : V 0 = 1) (rv : R.germ =ᶠ[𝓝[≠] 0] fun q ↦ q^t*d*V q)
    (tV : taylorAtZero V = map (Rat.castHom ℂ) (expand R.width R.width_pos.ne' S.val)) : R.fieldEquation :=
  single_equation_at_cusp_of_criterion (.ofIntegerCDT cdt) hn x nx divisor pattern G hG mer atPoint R other
    S s₀ sp t d d0 da V hv v₀ rv tV (fun _ _ _ _ ↦ trivial)

/-- For the zero-pattern branch of the rational Fourier function, integer CDT
alone suffices to place its actual analytic radical, with the exact power
equation, in the arithmetic congruence Fourier field. -/
theorem single_field_equation_of_integerCDT (cdt : IntegerCDT) {N ℓ : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible hn.ne' x ℓ)
    (pattern : Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ x nx)) = 0) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, ComplexFourier.rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      ∃ R : CuspRoot ℓ F, R.fieldEquation := by
  let pos := (Fact.out : ℓ.Prime).pos
  obtain ⟨G,hG⟩ := exists_rational_expansion x.val nx
  obtain ⟨F,mer,atPoint,root,other,A,B,b,c,U,nc,hu,u₀,series,repr,cusp⟩ :=
    roots_and_rational_cusp hn x nx G hG ℓ 1 pos divisor
  have plain : (fun z : ℍ ↦ F z) = evaluateOnGammaZero hn A / evaluateOnGammaZero hn B := funext repr
  obtain ⟨z,pt,_⟩ := regular_points hn one_pos repr nc hu u₀ cusp
  obtain ⟨R⟩ := root_with_width pos root (plain ▸ (ComplexFourier.plane_radicands_modular hn one_pos A B).1) ⟨z,pt⟩
  obtain ⟨S,t,d,V,s₀,sp,nz,da,hv,v₀,rv,tv⟩ := plain_cusp_series hn G hG.1 R nc hu u₀ series repr cusp
  exact ⟨F,mer,atPoint,R,single_equation_at_cusp cdt hn x nx divisor pattern G hG mer atPoint R other
    S s₀ sp t d nz da V hv v₀ rv tv⟩

end OggCES.J0.PadicDisc

