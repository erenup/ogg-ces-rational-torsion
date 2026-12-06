import OggCES.JStabilizer
import OggCES.AnalyticConstancy

/-! # Holomorphic level-one functions meromorphic at the cusp

Successively subtract powers of j to remove the actual complex Laurent
principal part. The remaining holomorphic weight-zero modular form is constant.
-/

section
noncomputable section

namespace OggCES.J0

open UpperHalfPlane Function Filter Polynomial ModularForm EisensteinSeries
open scoped Manifold MatrixGroups Topology

private theorem levelOne_periodic_of_translation {f : ℍ → ℂ} {h : ℝ} (hf : ∀ τ : ℍ, f (h +ᵥ τ) = f τ) :
    Periodic (f ∘ ofComplex) h := by
  intro w
  by_cases hw : 0 < w.im
  · have hwh : 0 < (w + h).im := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos hwh, ofComplex_apply_of_im_pos hw]
    convert hf ⟨w, hw⟩ using 2
    ext
    simp [add_comm]
  · have : (w + h).im ≤ 0 := by simpa using not_lt.mp hw
    simp [comp_apply, ofComplex_apply_of_im_nonpos this,
      ofComplex_apply_of_im_nonpos (not_lt.mp hw)]

theorem analyticJ_holomorphic : MDiff analyticJ := by
  exact ((ModularFormClass.holo E₄).pow 3).div
    (CuspFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem analyticJ_cusp_eq : ∀ᶠ q : ℂ in 𝓝[≠] 0, cuspFunction 1 analyticJ q = analyticJUnit q / q := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q h0 hq
  have hq0 : q ≠ 0 := h0
  have hz := Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one (mem_ball_zero_iff.mp hq) hq0 (h := 1)
  let z : ℍ := ⟨Periodic.invQParam 1 q,hz⟩
  have hval : cuspFunction 1 analyticJ q = analyticJ z := by
    simpa [z,ofComplex_apply_of_im_pos hz] using!
      Periodic.cuspFunction_eq_of_nonzero 1 (analyticJ ∘ ofComplex) hq0
  rw [hval,analyticJ_eq_unit_div_q]
  simp [z,Periodic.qParam_right_inv one_ne_zero hq0]

/-- As the standard cusp is approached, j eventually avoids every finite set. -/
theorem analyticJ_tendsto_cofinite : Tendsto analyticJ atImInfty cofinite := by
  have e : cuspFunction 1 analyticJ =ᶠ[𝓝[≠] 0] analyticJUnit / id := analyticJ_cusp_eq
  have ord : meromorphicOrderAt (cuspFunction 1 analyticJ) 0 < 0 := by
    rw [meromorphicOrderAt_congr e,meromorphicOrderAt_div analyticJUnit_analytic.meromorphicAt
      analyticAt_id.meromorphicAt,meromorphicOrderAt_id,analyticJUnit_analytic.meromorphicOrderAt_eq,
      analyticJUnit_analytic.analyticOrderAt_eq_zero.mpr (by simp)]
    norm_num
    decide
  have h := (tendsto_cobounded_of_meromorphicOrderAt_neg ord).comp
    ((Periodic.qParam_tendsto (h := 1) zero_lt_one).comp tendsto_coe_atImInfty)
  have ev : (cuspFunction 1 analyticJ ∘ Periodic.qParam 1 ∘ ((↑) : ℍ → ℂ)) = analyticJ := by
    funext z
    change cuspFunction 1 analyticJ (Periodic.qParam 1 z) = _
    have per : Periodic (analyticJ ∘ ofComplex) 1 := levelOne_periodic_of_translation (fun t ↦ by
      rw [← modular_T_smul]
      exact analyticJ_invariant _ t)
    exact eq_cuspFunction z one_ne_zero per
  rw [ev,Metric.cobounded_eq_cocompact] at h
  exact h.mono_right Filter.cocompact_le_cofinite

theorem exists_polynomial_analyticJ_ne_zero {P : ℂ[X]} (hp : P ≠ 0) :
    ∃ z : ℍ, P.eval (analyticJ z) ≠ 0 :=
  (analyticJ_tendsto_cofinite.eventually
    (show ∀ᶠ x in Filter.cofinite, ¬ P.IsRoot x from
      (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite)).exists

private theorem const_of_regular {f : ℍ → ℂ} (hol : MDiff f)
    (inv : ∀ (g : SL(2,ℤ)) z, f (g • z) = f z)
    {A : ℂ → ℂ} (ha : AnalyticAt ℂ A 0) (he : cuspFunction 1 f =ᶠ[𝓝[≠] 0] A) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  apply eq_const_of_nonnegative_cusp_orders (N := 1) one_pos hol (fun g _ z ↦ inv g z)
  intro g
  have eg : cuspGerm 1 f g = cuspFunction 1 f := by
    change cuspFunction (gammaZeroCuspWidth 1 g) (fun z : ℍ ↦ f (g • z)) = _
    have hfun : (fun z : ℍ ↦ f (g • z)) = f := funext (inv g)
    rw [hfun]
    simp [gammaZeroCuspWidth]
  rw [eg]
  exact ⟨(MeromorphicAt.meromorphicAt_congr he).2 ha.meromorphicAt,
    meromorphicOrderAt_congr he ▸ ha.meromorphicOrderAt_nonneg⟩

private theorem divide_by_q {D : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (h0 : D 0 = 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ ∀ᶠ q in 𝓝 (0 : ℂ), D q = q * V q := by
  have pos := (hD.analyticOrderAt_ne_zero).2 h0
  have ge : (1 : ℕ∞) ≤ analyticOrderAt D 0 := Order.one_le_iff_ne_zero.mpr pos
  obtain ⟨V,hv,he⟩ := (natCast_le_analyticOrderAt hD (n := 1)).mp ge
  exact ⟨V,hv,by simpa using he⟩

private theorem polynomial_of_pole_bound (n : ℕ) {f : ℍ → ℂ} (hol : MDiff f)
    (inv : ∀ (g : SL(2,ℤ)) z, f (g • z) = f z)
    (A : ℂ → ℂ) (ha : AnalyticAt ℂ A 0)
    (he : ∀ᶠ q : ℂ in 𝓝[≠] 0, q^n * cuspFunction 1 f q = A q) :
    ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z : ℍ, f z = P.eval (analyticJ z) := by
  induction n generalizing f A with
  | zero =>
    obtain ⟨c,rfl⟩ := const_of_regular hol inv ha (by
      filter_upwards [he] with q hq
      simpa using hq)
    exact ⟨C c, by simp, by simp⟩
  | succ n ih =>
    let c := A 0
    let D := fun q : ℂ ↦ A q - c * (analyticJUnit q)^(n+1)
    have hD : AnalyticAt ℂ D 0 := ha.sub (analyticAt_const.mul (analyticJUnit_analytic.pow _))
    obtain ⟨V,hv,hd⟩ := divide_by_q hD (by simp [D,c])
    let h := fun z : ℍ ↦ f z - c * (analyticJ z)^(n+1)
    have holh : MDiff h := hol.sub (mdifferentiable_const.mul (analyticJ_holomorphic.pow _))
    have invh (g : SL(2,ℤ)) (z : ℍ) : h (g • z) = h z := by
      exact congrArg₂ (· - ·) (inv g z) (congrArg (fun w : ℂ ↦ c*w^(n+1)) (analyticJ_invariant g z))
    have eh : ∀ᶠ q : ℂ in 𝓝[≠] 0, q^n * cuspFunction 1 h q = V q := by
      filter_upwards [he,analyticJ_cusp_eq,nhdsWithin_le_nhds hd,self_mem_nhdsWithin] with q hf hj hd hq
      have hn : q ≠ 0 := hq
      have cusp : cuspFunction 1 h q = cuspFunction 1 f q - c * (cuspFunction 1 analyticJ q)^(n+1) := by
        simp [h,cuspFunction,Periodic.cuspFunction_eq_of_nonzero 1 _ hn]
      apply mul_left_cancel₀ hn
      calc
        q*(q^n * cuspFunction 1 h q) =
            q^(n+1) * cuspFunction 1 f q - c * (analyticJUnit q)^(n+1) := by
          rw [cusp,hj,div_pow]
          field_simp
          ring
        _ = D q := by rw [hf]
        _ = q*V q := hd
    obtain ⟨P,deg,eval⟩ := ih holh invh V hv eh
    refine ⟨P + C c * X^(n+1), (natDegree_add_le ..).trans ?_, ?_⟩
    · exact max_le (by omega) (by simp [natDegree_C_mul_X_pow_le])
    · intro z
      have hz := eval z
      change f z - c*(analyticJ z)^(n+1) = _ at hz
      simp [sub_eq_iff_eq_add.mp hz]

/-- Every level-one modular function which is holomorphic on ℍ and
meromorphic at infinity is a polynomial in the analytic j-invariant. -/
theorem levelOne_function_polynomial {f : ℍ → ℂ} (hol : MDiff f)
    (inv : ∀ (g : SL(2,ℤ)) z, f (g • z) = f z) (mer : MeromorphicAt (cuspFunction 1 f) 0) :
    ∃ P : ℂ[X], ∀ z : ℍ, f z = P.eval (analyticJ z) := by
  obtain ⟨n,hn⟩ := mer
  obtain ⟨P,_,he⟩ := polynomial_of_pole_bound n hol inv
    (fun z : ℂ ↦ (z-0)^n • cuspFunction 1 f z) hn (by simp)
  exact ⟨P,he⟩

end OggCES.J0
