import OggCES.MeromorphicRootGluing
import OggCES.TraceCongruence
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # The finite-index transformation law of a meromorphic root

The root may vanish and may have poles on the upper half-plane. Its
translates have the same power as meromorphic germs. The identity
theorem gives a constant multiplier, evaluated at any ordinary
nonzero value to obtain its character.
-/

section
noncomputable section

namespace OggCES.J0

open Set Filter Function UpperHalfPlane
open scoped Topology MatrixGroups ModularForm

private theorem eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE {U : Set ℂ} {f g : ℂ → ℂ} :
    f =ᶠ[codiscreteWithin U] g ↔ ∀ x ∈ U, ∀ᶠ y in 𝓝[≠] x, y ∈ U → f y = g y := by
  simp [EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE,
    Set.union_def, imp_iff_not_or, or_comm]

private abbrev half : Set ℂ := {z | 0 < z.im}

abbrev meromorphicRootMobius (g : SL(2,ℤ)) (z : ℂ) : ℂ := ↑(g • ofComplex z)

private theorem det_pos (g : SL(2,ℤ)) : 0 < (g : GL (Fin 2) ℝ).val.det := by
  change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ)
  rw [Matrix.SpecialLinearGroup.det_mapGL]
  exact zero_lt_one

theorem meromorphicRootMobius_analytic (g : SL(2,ℤ)) (w : ℍ) : AnalyticAt ℂ (meromorphicRootMobius g) w :=
  analyticAt_smul (g := (g : GL (Fin 2) ℝ)) (det_pos g) w

theorem meromorphicRootMobius_punctured (g : SL(2,ℤ)) (w : ℍ) :
    Tendsto (meromorphicRootMobius g) (𝓝[≠] (w : ℂ)) (𝓝[≠] ((g • w : ℍ) : ℂ)) := by
  have h := (meromorphicRootMobius_analytic g w).differentiableAt.hasDerivAt.tendsto_nhdsNE
    (deriv_smul_ne_zero (g := (g : GL (Fin 2) ℝ)) (det_pos g) w)
  simpa only [meromorphicRootMobius, ofComplex_apply] using h

/-- Invariance as punctured germs gives pointwise invariance for a
root in meromorphic normal form, including at its poles. -/
theorem meromorphicRoot_invariant_of_germs {R : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (g : SL(2,ℤ))
    (germs : ∀ z : ℍ, R ∘ meromorphicRootMobius g =ᶠ[𝓝[≠] (z : ℂ)] R) (z : ℍ) :
    R ((g • z : ℍ) : ℂ) = R z := by
  have pos : 0 < (meromorphicRootMobius g z).im := (g • ofComplex (z : ℂ) : ℍ).im_pos
  have h : MeromorphicNFAt (R ∘ meromorphicRootMobius g) (z : ℂ) :=
    (normal pos).comp_analyticAt (meromorphicRootMobius_analytic g z)
  simpa [meromorphicRootMobius] using
    ((h.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (normal z.im_pos)).mp (germs z)).eq_of_nhds

/-- For a fixed integral matrix, rotation of a meromorphic root with
invariant power is multiplication by a single scalar root of unity. -/
theorem meromorphicRoot_transform_scalar {f R : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (pow : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z : ℂ)] f) (g : SL(2,ℤ))
    (inv : ∀ z : ℍ, f ((g • z : ℍ) : ℂ) = f z) :
    ∃ c : ℂ, c^n = 1 ∧ ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = c * R z := by
  have comp : MeromorphicNFOn (R ∘ meromorphicRootMobius g) half := by
    intro z hz
    let w : ℍ := ⟨z,hz⟩
    have h : 0 < (meromorphicRootMobius g z).im := (g • ofComplex z : ℍ).im_pos
    exact (normal h).comp_analyticAt (meromorphicRootMobius_analytic g w)
  have same : (R ∘ meromorphicRootMobius g)^n =ᶠ[codiscreteWithin half] R^n := by
    apply eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
    intro z hz
    let w : ℍ := ⟨z,hz⟩
    filter_upwards [(meromorphicRootMobius_punctured g w).eventually (pow (g • w)), pow w] with u h₁ h₂ hu
    change R (meromorphicRootMobius g u)^n = R u^n
    change R (meromorphicRootMobius g u)^n = f (meromorphicRootMobius g u) at h₁
    rw [h₁, show R u^n = f u from h₂]
    simpa [meromorphicRootMobius, ofComplex_apply_of_im_pos hu] using inv (⟨u,hu⟩ : ℍ)
  obtain ⟨c,hc,hval⟩ := meromorphic_roots_eq_up_to_scalar isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩) comp normal hn same
  exact ⟨c,hc,fun z ↦ by simpa [meromorphicRootMobius,Function.comp_def,Pi.smul_apply] using hval z.im_pos⟩

/-- Transformation of a root on any discrete modular subgroup. Its
kernel has relative index dividing n, even for roots with poles. -/
theorem meromorphicRoot_character {Γ : Subgroup SL(2,ℤ)} {R f : ℂ → ℂ} {n : ℕ} (hn : 0 < n)
    (normal : MeromorphicNFOn R {z | 0 < z.im})
    (pow : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z : ℂ)] f)
    (nonzero : ∃ z : ℍ, R z ≠ 0) (inv : ∀ g : Γ, ∀ z : ℍ, f ((g.val • z : ℍ) : ℂ) = f z) :
    ∃ χ : Γ →* rootsOfUnity n ℂ, (∀ g : Γ, ∀ z : ℍ,
      R ((g.val • z : ℍ) : ℂ) = (χ g : ℂˣ) * R z) ∧ χ.ker.FiniteIndex ∧ χ.ker.index ∣ n := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  choose c hp trans using fun g : Γ ↦ meromorphicRoot_transform_scalar hn normal pow g.val (inv g)
  obtain ⟨z,hz⟩ := nonzero
  let χ : Γ →* rootsOfUnity n ℂ := {
    toFun g := rootsOfUnity.mkOfPowEq _ (hp g)
    map_one' := by
      apply Subtype.ext
      apply Units.ext
      change c 1 = 1
      apply mul_right_cancel₀ hz
      simpa using (trans 1 z).symm
    map_mul' g h := by
      apply Subtype.ext
      apply Units.ext
      change c (g*h) = c g*c h
      apply mul_right_cancel₀ hz
      rw [← trans, Subgroup.coe_mul,mul_smul,trans g,trans h,mul_assoc] }
  refine ⟨χ,trans,inferInstance,?_⟩
  rw [Subgroup.index_ker]
  exact (Subgroup.card_subgroup_dvd_card χ.range).trans (dvd_of_eq (Complex.card_rootsOfUnity n))

/-- The nonzero meromorphic root is invariant under a subgroup of finite
index in the ambient modular group. The input level is principal. -/
theorem exists_finiteIndex_meromorphic_root (N n : ℕ) [NeZero N] (hn : 0 < n)
    {f : ℂ → ℂ} (mer : MeromorphicOn f {z | 0 < z.im})
    (nonzero : ∀ z : ℂ, 0 < z.im → meromorphicOrderAt f z ≠ ⊤)
    (divides : ∀ z : ℂ, 0 < z.im → (n : ℤ) ∣ (meromorphicOrderAt f z).untop₀)
    (inv : ∀ g : CongruenceSubgroup.Gamma N, ∀ z : ℍ, f ((g.val • z : ℍ) : ℂ) = f z) :
    ∃ (R : ℂ → ℂ) (H : Subgroup SL(2,ℤ)), MeromorphicNFOn R {z | 0 < z.im} ∧
      (∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z : ℂ)] f) ∧ H.FiniteIndex ∧ H ≤ CongruenceSubgroup.Gamma N ∧
      ∀ g ∈ H, ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = R z := by
  obtain ⟨R,normal,power⟩ := exists_meromorphic_root_upperHalfPlane mer nonzero hn divides
  have ev := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (mer Complex.I (by simp))).mp
    (nonzero Complex.I (by simp))
  have ex : ∃ z : ℍ, R z ≠ 0 := by
    obtain ⟨a,⟨ha,p⟩,h⟩ := ((ev.and (power Complex.I (by simp))).and
      (mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds (show 0 < Complex.I.im by simp)))).exists
    exact ⟨⟨a,h⟩,fun hz ↦ ha (by simpa [Pi.pow_apply,hz,zero_pow hn.ne'] using p.symm)⟩
  obtain ⟨χ,trans,fi,_⟩ := meromorphicRoot_character hn normal (fun z ↦ power z z.im_pos) ex inv
  let Γ := CongruenceSubgroup.Gamma N
  refine ⟨R,χ.ker.map Γ.subtype,normal,fun z ↦ power z z.im_pos,?_,?_,?_⟩
  · rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp fi) (Subgroup.finiteIndex_iff.mp inferInstance)
  · rintro _ ⟨g,_,rfl⟩
    exact g.property
  · rintro _ ⟨g,hg,rfl⟩ z
    have h : χ g = 1 := hg
    simpa [h] using trans g z

/-- A holomorphic function on a punctured neighbourhood whose positive
power is meromorphic is itself meromorphic at the puncture. -/
theorem meromorphicAt_of_pow_at_cusp {n : ℕ} (hn : 0 < n) {G : ℂ → ℂ}
    (diff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ G z)
    (mer : MeromorphicAt (G^n) 0) : MeromorphicAt G 0 := by
  obtain ⟨k,hk⟩ := mer
  let d := (k+1)*n-k
  have kn : k < (k+1)*n := by
    calc k < k+1 := Nat.lt_succ_self k
         _ = (k+1)*1 := (Nat.mul_one _).symm
         _ ≤ _ := Nat.mul_le_mul_left _ hn
  have dn : d ≠ 0 := Nat.sub_ne_zero_of_lt kn
  have dk : d+k = (k+1)*n := Nat.sub_add_cancel kn.le
  let H := fun z : ℂ ↦ z^(k+1)*G z
  have hf : AnalyticAt ℂ (fun z : ℂ ↦ z^k*(G z)^n) 0 := by
    simpa only [sub_zero,smul_eq_mul,Pi.pow_apply] using hk
  have eqn (z : ℂ) : H z^n = z^d*(z^k*(G z)^n) := by
    rw [← mul_assoc,← pow_add,dk,pow_mul,mul_pow]
  have lim : Tendsto (fun z ↦ H z^n) (𝓝 0) (𝓝 0) := by
    simpa only [eqn,zero_pow dn,zero_mul,Pi.pow_apply,id_eq] using ((continuous_id.pow d).continuousAt.tendsto.mul hf.continuousAt.tendsto)
  have cont : ContinuousAt H 0 := by
    have zero : H 0 = 0 := by simp [H]
    rw [ContinuousAt, zero, Metric.tendsto_nhds]
    intro ε he
    filter_upwards [(Metric.tendsto_nhds.mp lim) (ε^n) (pow_pos he _)] with z hz
    simp only [dist_zero_right, norm_pow] at hz ⊢
    exact lt_of_not_ge fun h ↦ (not_lt_of_ge (pow_le_pow_left₀ he.le h n)) hz
  have analytic := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.mono (fun z h ↦ ((differentiableAt_id.pow (k+1)).mul h : DifferentiableAt ℂ H z))) cont
  refine ⟨k+1,?_⟩
  rw [show (fun z : ℂ ↦ (z-0)^(k+1) • G z) = H by ext z; simp [H]]
  exact analytic


/-- A periodic meromorphic root on the upper half-plane has a meromorphic
cusp germ at any compatible width. The power identity is required only
on punctured neighbourhoods, so the input can have arbitrary pole values. -/
theorem meromorphicInParameter_root {n w : ℕ} (hn : 0 < n) (hw : 0 < w) {r f : ℍ → ℂ}
    (normal : ∀ z : ℍ, MeromorphicNFAt (r ∘ ofComplex) (z : ℂ))
    (power : ∀ z : ℍ, (r ∘ ofComplex)^n =ᶠ[𝓝[≠] (z : ℂ)] f ∘ ofComplex)
    (period : Periodic (r ∘ ofComplex) (w : ℝ)) (param : TraceCongruence.MeromorphicInParameter w f) :
    TraceCongruence.MeromorphicInParameter w r := by
  obtain ⟨A,hA,rep⟩ := param
  let q := Periodic.qParam (w : ℝ)
  have wh : (0 : ℝ) < w := by exact_mod_cast hw
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop 0)
  have high : ∀ᶠ z in comap Complex.im atTop,
      DifferentiableAt ℂ (r ∘ ofComplex) z ∧ (r ∘ ofComplex) z ^ n = A (q z) := by
    filter_upwards [pos, (Periodic.qParam_tendsto wh).eventually hA.eventually_analyticAt] with z hz h
    let u : ℍ := ⟨z,hz⟩
    have aq : AnalyticAt ℂ (A ∘ q) z :=
      h.comp (by unfold Periodic.qParam; fun_prop)
    have same : (r ∘ ofComplex)^n =ᶠ[𝓝[≠] z] A ∘ q := by
      refine (power u).trans ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with x hx
      change f (ofComplex x) = A (q x)
      simpa [ofComplex_apply_of_im_pos hx] using rep (⟨x,hx⟩ : ℍ)
    have ord := aq.meromorphicOrderAt_nonneg
    rw [← meromorphicOrderAt_congr same, meromorphicOrderAt_pow (normal u).meromorphicAt] at ord
    have ar : AnalyticAt ℂ (r ∘ ofComplex) z := by
      apply (normal u).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      cases ho : meromorphicOrderAt (r ∘ ofComplex) (u : ℂ) with
      | top => simp
      | coe a =>
        change meromorphicOrderAt (r ∘ ofComplex) z = (a : WithTop ℤ) at ho
        rw [ho] at ord
        norm_cast at ord ⊢
        exact nonneg_of_mul_nonneg_right ord (by exact_mod_cast hn : (0:ℤ) < n)
    exact ⟨ar.differentiableAt,
      (((ar.pow n).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        aq.meromorphicNFAt).mp same).eq_of_nhds⟩
  let G := Periodic.cuspFunction (w : ℝ) (r ∘ ofComplex)
  have eqn : G^n =ᶠ[𝓝[≠] 0] A := by
    filter_upwards [self_mem_nhdsWithin, (Periodic.invQParam_tendsto wh).eventually high] with x hx hv
    change G x^n = A x
    rw [show G x = (r ∘ ofComplex) (Periodic.invQParam (w : ℝ) x) from
      Periodic.cuspFunction_eq_of_nonzero _ _ hx]
    simpa [q,Periodic.qParam_right_inv wh.ne' hx] using hv.2
  have mer := meromorphicAt_of_pow_at_cusp hn
    (Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero wh period (high.mono fun _ ↦ And.left))
    ((MeromorphicAt.meromorphicAt_congr eqn).mpr hA)
  exact TraceCongruence.meromorphicInParameter_of_cuspFunction hw period mer


/-- A finite-index invariant root inherits meromorphicity at every cusp
of its power. The period of a slash translate is obtained from an actual
parabolic element of the finite-index subgroup. -/
theorem meromorphicRoot_at_all_cusps {n : ℕ} (hn : 0 < n) {R f : ℂ → ℂ}
    (normal : MeromorphicNFOn R {z | 0 < z.im}) (power : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z : ℂ)] f)
    {H : Subgroup SL(2,ℤ)} (fi : H.FiniteIndex)
    (invariant : ∀ g ∈ H, ∀ z : ℍ, R ((g • z : ℍ) : ℂ) = R z)
    (cusps : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧
      TraceCongruence.MeromorphicInParameter w ((fun z : ℍ ↦ f z) ∣[(0 : ℤ)] g)) (g : SL(2,ℤ)) :
    ∃ v : ℕ, 0 < v ∧ TraceCongruence.MeromorphicInParameter v ((fun z : ℍ ↦ R z) ∣[(0 : ℤ)] g) := by
  have inv (a : SL(2,ℤ)) (ha : a ∈ H) : (fun z : ℍ ↦ R z) ∣[(0 : ℤ)] a = fun z : ℍ ↦ R z := by
    simpa [ModularForm.SL_slash_def] using funext (invariant a ha)
  obtain ⟨u,hu,p⟩ := TraceCongruence.exists_periodic_slash fi inv g
  obtain ⟨w,hw,base⟩ := cusps g
  simp only [ModularForm.SL_slash_def,neg_zero,zpow_zero,mul_one] at base p ⊢
  have vpos := Nat.mul_pos hw hu
  refine ⟨w*u,vpos,meromorphicInParameter_root hn vpos ?_ ?_ ?_ (base.of_dvd vpos (dvd_mul_right _ _))⟩
  · intro z
    have pos : 0 < (meromorphicRootMobius g z).im := (g • ofComplex (z : ℂ) : ℍ).im_pos
    exact (normal pos).comp_analyticAt (meromorphicRootMobius_analytic g z)
  · intro z
    exact (meromorphicRootMobius_punctured g z).eventually (power (g • z))
  · simpa only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] using p.nat_mul w

end OggCES.J0
