import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.RadicalConjugates
import OggCES.CDTSubmoduleTrace

/-! Cyclotomic coefficient conjugates of rationally shifted products with
rational Laurent unit factors. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open Function Filter PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup NumberField
open scoped Topology MatrixGroups Manifold NumberField

theorem shift_qParam {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (a : ℕ) (z : ℍ) :
    Periodic.qParam w ((((a:ℝ)/r) +ᵥ z):ℍ) =
      RationalTranslation.phase (w*r)^a * Periodic.qParam w z := by
  simp only [Periodic.qParam,RationalTranslation.phase,coe_vadd,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_inv,Complex.ofReal_mul,Nat.cast_mul,Complex.ofReal_one,div_one,
    ← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  have nw : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have nr : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- Recover the global convergent series from a genuine periodic weak form
and a holomorphic germ of its cusp function. -/
theorem expansion_of_analytic_germ {w : ℕ} (hw : 0 < w) {F : ℍ → ℂ} (hol : MDiff F)
    (per : Periodic (F ∘ ofComplex) (w:ℝ)) {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0)
    (germ : cuspFunction w F =ᶠ[𝓝[≠] 0] A) :
    Expansion w (fun i ↦ (taylorAtZero A).coeff i) F := by
  have wr : 0 < (w:ℝ) := by exact_mod_cast hw
  have tq := (Periodic.qParam_tendsto wr).comp tendsto_coe_atImInfty
  have tq' : Tendsto (fun z : ℍ ↦ Periodic.qParam w z) atImInfty (𝓝[≠] (0:ℂ)) := tq
  have limit : Tendsto F atImInfty (𝓝 (A 0)) := (hA.continuousAt.tendsto.comp (tq.mono_right nhdsWithin_le_nhds)).congr'
    ((tq'.eventually germ).mono fun z hz ↦ hz.symm.trans (eq_cuspFunction z wr.ne' per))
  have bdd : IsBoundedAtImInfty F := limit.isBigO_one ℝ
  have atZero := analyticAt_cuspFunction_zero wr per hol bdd
  have eq := taylorAtZero_congr ((atZero.meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hA.meromorphicNFAt).mp germ)
  have qeq : taylorAtZero (cuspFunction w F) = qExpansion w F := by ext; simp [taylorAtZero,qExpansion_coeff]
  rw [← eq,qeq]
  exact expansion_of_qExpansion hw per hol bdd

private theorem periodic_shift {w : ℕ} {H : ℍ → ℂ} (h : Periodic (H ∘ ofComplex) (w:ℝ)) (r a : ℕ) :
    Periodic (shiftBy r a H ∘ ofComplex) (w:ℝ) := by
  apply OggCES.Compat.periodic_comp_ofComplex
  intro z
  have he := h ((((a:ℝ)/r)+ᵥ z:ℍ):ℂ)
  simpa only [shiftBy,← add_vadd,Function.comp_apply,← coe_vadd,ofComplex_apply,
    add_comm (_:ℂ) (w:ℝ),add_comm ((a:ℝ)/r) (w:ℝ)] using he

theorem shifted_pair_expansion {w r : ℕ} (hw : 0 < w) (hr : 0 < r) (a : ℕ) {H J : ℍ → ℂ}
    (hH : Periodic (H ∘ ofComplex) (w:ℝ)) (hJ : Periodic (J ∘ ofComplex) (w:ℝ))
    (hol : MDiff (shiftBy r a H * J)) {A B : ℂ → ℂ} (an : AnalyticAt ℂ A 0) (bn : AnalyticAt ℂ B 0)
    (t : ℤ) {c : ℂ} (nc : c ≠ 0)
    (eH : cuspFunction w H =ᶠ[𝓝[≠] 0] fun q ↦ q^t*c*A q)
    (eJ : cuspFunction w J =ᶠ[𝓝[≠] 0] fun q ↦ q^(-t)*c⁻¹*B q) :
    let μ := RationalTranslation.phase (w*r)^a
    Expansion w (fun i ↦ (rescale μ (taylorAtZero A) * taylorAtZero B).coeff i)
      (μ^(-t) • (shiftBy r a H * J)) := by
  let μ := RationalTranslation.phase (w*r)^a
  let G := (μ^(-t)) • (shiftBy r a H * J)
  have nu : μ ≠ 0 := pow_ne_zero _ ((RationalTranslation.phase_primitive (Nat.mul_pos hw hr)).ne_zero (Nat.mul_pos hw hr).ne')
  have hA : AnalyticAt ℂ (fun q : ℂ ↦ A (μ*q)) 0 :=
    (show AnalyticAt ℂ A (μ*0) by simpa using an).comp (f := fun q : ℂ ↦ μ*q) (analyticAt_const.mul analyticAt_id)
  have hG : MDiff G := mdifferentiable_const.mul hol
  have per : Periodic (G ∘ ofComplex) (w:ℝ) := fun z ↦ congrArg (fun v : ℂ ↦ μ^(-t)*v)
    (congrArg₂ (·*·) (periodic_shift hH r a z) (hJ z))
  have wr : 0 < (w:ℝ) := by exact_mod_cast hw
  have disc : ∀ᶠ q in 𝓝[≠] (0:ℂ), ‖q‖ < 1 := mem_nhdsWithin_of_mem_nhds
    (by simpa [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℂ) one_pos)
  have germ : cuspFunction w G =ᶠ[𝓝[≠] 0] (fun q : ℂ ↦ A (μ*q)) * B := by
    filter_upwards [self_mem_nhdsWithin,disc,(phase_punctured nu).eventually eH,eJ] with q nq small hp hj
    let z : ℍ := ⟨Periodic.invQParam w q,Periodic.im_invQParam_pos_of_norm_lt_one wr small nq⟩
    have coord : Periodic.qParam w z = q := Periodic.qParam_right_inv wr.ne' nq
    have eq₁ := eq_cuspFunction ((((a:ℝ)/r)+ᵥ z):ℍ) wr.ne' hH
    have eq₂ := eq_cuspFunction z wr.ne' hJ
    rw [shift_qParam hw hr a z,coord] at eq₁
    rw [coord] at eq₂
    change cuspFunction w H (μ*q) = (μ*q)^t*c*A (μ*q) at hp
    rw [eq₁] at hp
    rw [eq₂] at hj
    rw [← coord,eq_cuspFunction z wr.ne' per,coord]
    change μ^(-t)*(H _ * J z) = A (μ*q)*B q
    rw [hp,hj,mul_zpow,zpow_neg,zpow_neg]
    field_simp [nu,nc,show q ≠ 0 from nq]
  have e := expansion_of_analytic_germ hw hG per (hA.mul bn) germ
  simpa only [taylorAtZero_mul hA bn,taylor_at_phase an nu,μ,G] using e

/-- An actual trace descent for a product of a rational Laurent unit and a
cyclotomically translated one. The scalar normalization makes the conjugate
weak forms exactly the rational translates indexed by the cyclotomic character. -/
theorem shifted_pair_congruence_of_criterion {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (ι : K →ₐ[ℚ] ℂ) {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    (ζ : K) (phase : ι ζ = RationalTranslation.phase (w*r)) (t : ℤ) {c : ℂ} (nc : c ≠ 0)
    {H J : ℍ → ℂ} (hH : Periodic (H ∘ ofComplex) (w:ℝ)) (hJ : Periodic (J ∘ ofComplex) (w:ℝ))
    {k : ℤ} (crit : IntegralTraceCriterion k) (allow : ∀ a : ℕ, shiftBy r a H * J ∈ crit.space)
    (forms : ∀ a : ℕ, ∃ (Γ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ), Γ.FiniteIndex ∧
      (∀ g, 0 < v g) ∧ shiftBy r a H * J ∈ weakForms Γ k v)
    {A B : ℂ → ℂ} (an : AnalyticAt ℂ A 0) (bn : AnalyticAt ℂ B 0)
    (eH : cuspFunction w H =ᶠ[𝓝[≠] 0] fun q ↦ q^t*c*A q)
    (eJ : cuspFunction w J =ᶠ[𝓝[≠] 0] fun q ↦ q^(-t)*c⁻¹*B q)
    (U V : PowerSeries ℚ) (su : taylorAtZero A = map (Rat.castHom ℂ) U)
    (sv : taylorAtZero B = map (Rat.castHom ℂ) V) {M : ℕ} (hM : 0 < M)
    (W : PowerSeries (𝓞 K)) (bound : map (algebraMap _ K) W =
      M • (rescale ζ (map (Rat.castHom K) U) * map (Rat.castHom K) V)) :
    shiftBy r 1 H * J ∈ congruence k := by
  let _ : NeZero (w*r) := ⟨(Nat.mul_pos hw hr).ne'⟩
  have hp : IsPrimitiveRoot ζ (w*r) := (IsPrimitiveRoot.map_iff_of_injective ι.injective).mp
    (phase ▸ RationalTranslation.phase_primitive (Nat.mul_pos hw hr))
  let a (σ : Gal(K/ℚ)) := ((hp.autToPow ℚ σ : ZMod (w*r)).val)
  let ξ := RationalTranslation.phase (w*r)
  have exponent (σ : Gal(K/ℚ)) : ι (σ ζ) = ξ^(a σ) := by
    dsimp only [ξ]
    rw [← phase,← map_pow]
    exact congrArg ι (hp.autToPow_spec ℚ σ).symm
  let X := rescale ζ (map (Rat.castHom K) U) * map (Rat.castHom K) V
  have common (i : ℕ) : ((W.coeff i : 𝓞 K) : K) = (M:K)*X.coeff i := by
    have h := congrArg (coeff i) bound
    rw [coeff_map, map_nsmul] at h
    simpa only [X, nsmul_eq_mul] using h
  have cm (σ : Gal(K/ℚ)) : map (ι.toRingHom.comp σ.toRingHom) X =
      rescale (ξ^a σ) (taylorAtZero A) * taylorAtZero B := by
    have rat (U : PowerSeries ℚ) : map (ι.toRingHom.comp σ.toRingHom) (map (Rat.castHom K) U) = map (Rat.castHom ℂ) U := by ext; simp
    dsimp only [X]
    rw [map_mul,← rescale_map,rat,rat,sv,su]
    exact congrArg (fun u : ℂ ↦ rescale u (map (Rat.castHom ℂ) U) * map (Rat.castHom ℂ) V) (exponent σ)
  let F (σ : Gal(K/ℚ)) := ((M:ℂ)*(ξ^(a σ))^(-t)) • (shiftBy r (a σ) H * J)
  have modl (σ : Gal(K/ℚ)) : ∃ (Γ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ), Γ.FiniteIndex ∧ (∀ g, 0 < v g) ∧ F σ ∈ weakForms Γ k v := by
    obtain ⟨Γ,v,fi,pos,h⟩ := forms (a σ)
    exact ⟨Γ,v,fi,pos,(weakForms Γ k v).smul_mem _ h⟩
  have expan (σ : Gal(K/ℚ)) : Expansion w (fun n ↦ ι (σ (W.coeff n : K))) (F σ) := by
    obtain ⟨_,_,_,_,wf⟩ := forms (a σ)
    have e := shifted_pair_expansion hw hr (a σ) hH hJ wf.1 an bn t nc eH eJ
    change Expansion w (fun n ↦ (rescale (ξ^a σ) (taylorAtZero A) * taylorAtZero B).coeff n) _ at e
    rw [← cm σ] at e
    intro z
    simp only [common,map_mul,map_natCast,mul_assoc]
    have heq (n : ℕ) : (map (ι.toRingHom.comp σ.toRingHom) X).coeff n = ι (σ (X.coeff n)) := by rw [coeff_map]; rfl
    simpa only [heq,F,ξ,
      Pi.smul_apply,smul_eq_mul,mul_assoc] using (e z).mul_left (M:ℂ)
  have cong := crit.of_conjugates ι w hw (fun n ↦ W.coeff n) F modl
    (fun s ↦ crit.space.smul_mem _ (allow (a s))) expan
  have identical : (ξ^(a 1))^(-t) • (shiftBy r (a 1) H * J) =
      ξ^(-t) • (shiftBy r 1 H * J) := by
    apply funext
    intro z
    have e₁ := shifted_pair_expansion hw hr (a (1:Gal(K/ℚ))) hH hJ (by obtain ⟨_,_,_,_,f⟩ := forms (a 1); exact f.1) an bn t nc eH eJ z
    have e₂ := shifted_pair_expansion hw hr 1 hH hJ (by obtain ⟨_,_,_,_,f⟩ := forms 1; exact f.1) an bn t nc eH eJ z
    have phase1 : ξ^a 1 = ξ := (exponent 1).symm.trans phase
    rw [phase1]
    change RationalTranslation.phase (w*r)^a 1 = _ at phase1
    rw [phase1] at e₁
    simp only [pow_one] at e₂
    exact e₁.unique e₂
  have hF : F 1 = ((M:ℂ)*ξ^(-t)) • (shiftBy r 1 H * J) := by dsimp only [F]; rw [← smul_smul,identical,smul_smul]
  rw [hF] at cong
  have nz : (M:ℂ)*ξ^(-t) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
    (zpow_ne_zero _ ((RationalTranslation.phase_primitive (Nat.mul_pos hw hr)).ne_zero (Nat.mul_pos hw hr).ne'))
  simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using (congruence k).smul_mem ((M:ℂ)*ξ^(-t))⁻¹ cong

theorem shifted_pair_congruence {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (cdt : IntegerCDT) (ι : K →ₐ[ℚ] ℂ) {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    (ζ : K) (phase : ι ζ = RationalTranslation.phase (w*r)) (t : ℤ) {c : ℂ} (nc : c ≠ 0)
    {H J : ℍ → ℂ} (hH : Periodic (H ∘ ofComplex) (w:ℝ)) (hJ : Periodic (J ∘ ofComplex) (w:ℝ))
    {k : ℤ} (forms : ∀ a : ℕ, ∃ (Γ : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ), Γ.FiniteIndex ∧
      (∀ g, 0 < v g) ∧ shiftBy r a H * J ∈ weakForms Γ k v)
    {A B : ℂ → ℂ} (an : AnalyticAt ℂ A 0) (bn : AnalyticAt ℂ B 0)
    (eH : cuspFunction w H =ᶠ[𝓝[≠] 0] fun q ↦ q^t*c*A q)
    (eJ : cuspFunction w J =ᶠ[𝓝[≠] 0] fun q ↦ q^(-t)*c⁻¹*B q)
    (U V : PowerSeries ℚ) (su : taylorAtZero A = map (Rat.castHom ℂ) U)
    (sv : taylorAtZero B = map (Rat.castHom ℂ) V) {M : ℕ} (hM : 0 < M)
    (W : PowerSeries (𝓞 K)) (bound : map (algebraMap _ K) W =
      M • (rescale ζ (map (Rat.castHom K) U) * map (Rat.castHom K) V)) :
    shiftBy r 1 H * J ∈ congruence k :=
  shifted_pair_congruence_of_criterion ι hw hr ζ phase t nc hH hJ (.ofIntegerCDT k cdt)
    (fun _ ↦ trivial) forms an bn eH eJ U V su sv hM W bound

end OggCES.J0.PadicDisc
