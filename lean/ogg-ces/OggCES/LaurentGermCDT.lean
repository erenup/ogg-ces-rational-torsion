import OggCES.BoundedGermCDT

/-! The Laurent-series version of the number-field CDT implication. A
power of the actual discriminant removes the finite principal part at infinity. -/

section
noncomputable section
namespace OggCES.J0.PadicDisc

open Function Filter UpperHalfPlane ModularForm TraceCongruence CongruenceFourier PowerSeries
open scoped Topology Manifold NumberField MatrixGroups

def deltaUnit (w : ℕ) : ℂ → ℂ := (fun q : ℂ ↦ eulerUnit (q^w))^24

theorem unit_integral {w : ℕ} (hw : 0 < w) : AnalyticAt ℂ (deltaUnit w) 0 ∧
    ∃ S : PowerSeries ℤ, taylorAtZero (deltaUnit w) = map (Int.castRingHom ℂ) S := by
  have h : AnalyticAt ℂ eulerUnit 0 := ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have ha : AnalyticAt ℂ (fun q : ℂ ↦ eulerUnit (q^w)) 0 :=
    (show AnalyticAt ℂ eulerUnit ((0:ℂ)^w) by simpa [hw.ne'] using h).comp (f := fun q : ℂ ↦ q^w) (by fun_prop)
  choose a eqn using euler_dilated_coeff_integral w hw
  have hS : taylorAtZero (fun q : ℂ ↦ eulerUnit (q^w)) = map (Int.castRingHom ℂ) (mk a) := by
    ext n
    simpa only [coeff_map,coeff_mk,Int.coe_castRingHom] using (eqn n).symm
  refine ⟨ha.pow 24,(mk a)^24,?_⟩
  rw [deltaUnit,RootExpansion.taylorAtZero_pow ha,hS,map_pow]

theorem delta_value {w : ℕ} (hw : 0 < w) (z : ℍ) :
    discriminant z = Periodic.qParam w z ^ w * deltaUnit w (Periodic.qParam w z) := by
  have qeq : Periodic.qParam w (z:ℂ)^w = Periodic.qParam 1 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,Complex.ofReal_natCast,Complex.ofReal_one,div_one]
    congr 1
    have nz : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp
  have h := (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable z.coe_im_pos).tprod_pow 24
  rw [discriminant_eq_q_prod,h]
  change _ = (Periodic.qParam w z)^w * eulerUnit ((Periodic.qParam w z)^w)^24
  rw [qeq]
  rfl

theorem delta_slash (m : ℕ) (g : SL(2,ℤ)) :
    (discriminant^m) ∣[(m:ℤ)*12] g = discriminant^m := by
  have fix := SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant g
  induction m with
  | zero => ext z; simp [SL_slash_apply]
  | succ m ih => simp only [pow_succ, Nat.cast_succ, add_mul, one_mul, mul_slash_SL2, ih, fix]

theorem weak_mul_delta {Γ : Subgroup SL(2,ℤ)} {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods) (m : ℕ) :
    discriminant^m * F ∈ weakForms Γ ((m:ℤ)*12+k) periods := by
  refine ⟨(CuspForm.discriminant.holo'.pow m).mul wf.1,fun g hg ↦ ?_,fun g ↦ ?_⟩
  · rw [mul_slash_SL2,delta_slash,wf.2.1 g hg]
  · obtain ⟨V,hV,rep⟩ := wf.2.2 g
    rw [mul_slash_SL2,delta_slash]
    let w := periods g
    let A := (id^w * deltaUnit w : ℂ → ℂ)
    have ha : AnalyticAt ℂ A 0 := (analyticAt_id.pow _).mul (unit_integral (pos g)).1
    refine ⟨A^m * V,(ha.pow m).meromorphicAt.mul hV,fun z ↦ ?_⟩
    change discriminant z ^ m * _ = (Periodic.qParam w z ^ w * deltaUnit w (Periodic.qParam w z))^m * _
    rw [delta_value (pos g) z,rep]

theorem ComplexBound.mul_integer_left {F : PowerSeries ℂ} (h : ComplexBound F) (B : PowerSeries ℤ) :
    ComplexBound (map (Int.castRingHom ℂ) B * F) := by
  obtain ⟨E,fin,M,pos,W,eqn⟩ := h
  let i := E.val.toRingHom.comp (algebraMap (integralClosure ℤ E) E)
  have square : map i (map (Int.castRingHom (integralClosure ℤ E)) B) = map (Int.castRingHom ℂ) B := by
    ext n
    simp [i]
  refine ⟨E,fin,M,pos,map (Int.castRingHom (integralClosure ℤ E)) B * W,?_⟩
  change PowerSeries.map i _ = _
  rw [map_mul,square,eqn]
  simp only [nsmul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- A finite principal part at infinity imposes no extra hypothesis on the
number-field CDT statement. Only one finite denominator for the holomorphic
factor of the Laurent expansion is needed. -/
theorem congruence_of_bounded_laurent
    (cdt : ∀ (E : IntermediateField ℚ ℂ) [NumberField E], NumberFieldCDT E.val)
    {Γ : Subgroup SL(2,ℤ)} (fi : Γ.FiniteIndex) {k : ℤ} {periods : SL(2,ℤ) → ℕ}
    (pos : ∀ g, 0 < periods g) {F : ℍ → ℂ} (wf : F ∈ weakForms Γ k periods)
    {w : ℕ} (hw : 0 < w) (per : Periodic (F ∘ ofComplex) (w:ℝ))
    (t : ℤ) (H : ℂ → ℂ) (hol : AnalyticAt ℂ H 0) (bound : ComplexBound (taylorAtZero H))
    (germ : cuspFunction w F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * H q) : F ∈ congruence k := by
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
  have bZ : ComplexBound (taylorAtZero Z) := by
    rw [show taylorAtZero Z = _ from taylorAtZero_mul ((analyticAt_id.pow s).mul (ha.pow m)) hol,
      taylorAtZero_mul (analyticAt_id.pow s) (ha.pow m),RootExpansion.taylorAtZero_pow analyticAt_id,
      RootExpansion.taylorAtZero_pow ha,taylor_id,hS]
    have eqn : PowerSeries.map (Int.castRingHom ℂ) ((X : PowerSeries ℤ)^s * S^m) =
        X^s * (PowerSeries.map (Int.castRingHom ℂ) S)^m := by rw [map_mul,map_pow,map_pow,map_X]
    rw [← eqn]
    exact bound.mul_integer_left _
  have congr := congruence_of_bounded_taylor cdt fi pos wk hw pg bdd (tc ▸ bZ)
  obtain ⟨L,hL,inv⟩ := congr
  refine ⟨L,hL,fun g hg ↦ ?_⟩
  have eqn := inv g hg
  rw [mul_slash_SL2,delta_slash] at eqn
  funext z
  exact mul_left_cancel₀ (pow_ne_zero m (discriminant_ne_zero z)) (congrFun eqn z)

end OggCES.J0.PadicDisc
