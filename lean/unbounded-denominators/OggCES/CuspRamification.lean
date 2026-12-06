module

public import OggCES.JLineFunctions
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Descent of meromorphic germs through a ramified cusp parameter -/

@[expose] public section
noncomputable section

namespace OggCES.J0

open Function Filter UpperHalfPlane
open scoped Topology Manifold MatrixGroups

/-- Meromorphicity descends through the complex branched covering q ↦ q^n
for functions holomorphic on a punctured neighbourhood of zero. -/
theorem meromorphicAt_of_comp_power {n : ℕ} (hn : 0 < n) {F : ℂ → ℂ}
    (diff : ∀ᶠ q in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ F q)
    (mer : MeromorphicAt (fun q : ℂ ↦ F (q^n)) 0) : MeromorphicAt F 0 := by
  obtain ⟨k,hk⟩ := mer
  let H := fun q : ℂ ↦ q^(k+1)*F q
  let r := fun q : ℂ ↦ q^((n:ℂ)⁻¹)
  have root (q : ℂ) : (r q)^n = q := Complex.cpow_nat_inv_pow q hn.ne'
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : Tendsto r (𝓝 0) (𝓝 0) := by
    have pos : 0 < ((n:ℂ)⁻¹).re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
      positivity
    have h := Complex.continuousAt_cpow_const_of_re_pos (z := 0) (Or.inl (by simp)) pos
    simpa [r, Complex.zero_cpow (inv_ne_zero hnC)] using h.tendsto
  let d := n*(k+1)-k
  have lt : k < n*(k+1) := by
    calc k < k+1 := Nat.lt_succ_self k
         _ = 1*(k+1) := (Nat.one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right _ hn
  have dn : d ≠ 0 := Nat.sub_ne_zero_of_lt lt
  have add : d+k = n*(k+1) := Nat.sub_add_cancel lt.le
  have hf : AnalyticAt ℂ (fun q : ℂ ↦ q^k * F (q^n)) 0 := by simpa using hk
  have eqn (q : ℂ) : H (q^n) = q^d*(q^k*F (q^n)) := by
    simp only [H,← pow_mul,← mul_assoc,← pow_add,add]
  have lim : Tendsto (fun q : ℂ ↦ H (q^n)) (𝓝 0) (𝓝 0) := by
    simpa only [eqn,zero_pow dn,zero_mul,Pi.pow_apply,id_eq] using
      ((continuous_id.pow d).continuousAt.tendsto.mul hf.continuousAt.tendsto)
  have cont : ContinuousAt H 0 := by
    have h := lim.comp hr
    simpa [ContinuousAt, Function.comp_def, root,H] using h
  have analytic := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.mono (fun z h ↦ ((differentiableAt_id.pow (k+1)).mul h : DifferentiableAt ℂ H z))) cont
  refine ⟨k+1,?_⟩
  rw [show (fun z : ℂ ↦ (z-0)^(k+1) • F z) = H by ext z; simp [H]]
  exact analytic

/-- A periodic function's Fourier coordinate at width n is obtained from
its width-one coordinate by q ↦ q^n on the punctured disc. -/
theorem cuspFunction_nat_width {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ}
    (per : Periodic (f ∘ ofComplex) 1) :
    cuspFunction n f =ᶠ[𝓝[≠] 0] fun q : ℂ ↦ cuspFunction 1 f (q^n) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q h0 hq
  have hq0 : q ≠ 0 := h0
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz := Periodic.im_invQParam_pos_of_norm_lt_one hnr (mem_ball_zero_iff.mp hq) hq0
  let z : ℍ := ⟨Periodic.invQParam n q,hz⟩
  have hval : cuspFunction n f q = f z := by
    simpa [z,ofComplex_apply_of_im_pos hz] using! Periodic.cuspFunction_eq_of_ne_zero (n:ℝ) (f ∘ ofComplex) hq0
  have eqn : Periodic.qParam 1 z = q^n := by
    have h : (Periodic.qParam n z)^n = Periodic.qParam 1 z := by
      simp only [Periodic.qParam, Complex.ofReal_natCast,Complex.ofReal_one,div_one,← Complex.exp_natCast_mul]
      congr 1
      field_simp
    rw [← h]
    simp [z, Periodic.qParam_right_inv hnr.ne' hq0]
  rw [hval, ← eqn, eq_cuspFunction z one_ne_zero per]

/-- A level-one periodic, holomorphic function meromorphic in some integral
width is meromorphic at the standard cusp. -/
theorem meromorphicAt_cuspFunction_one_of_nat_width {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ}
    (hol : MDiff f) (per : Periodic (f ∘ ofComplex) 1) (mer : MeromorphicAt (cuspFunction n f) 0) :
    MeromorphicAt (cuspFunction 1 f) 0 := by
  apply meromorphicAt_of_comp_power hn _ ((MeromorphicAt.meromorphicAt_congr (cuspFunction_nat_width hn per)).mp mer)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) zero_lt_one)] with q h0 hq
  have hq0 : q ≠ 0 := h0
  have hz := Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one (mem_ball_zero_iff.mp hq) hq0 (h := 1)
  exact Periodic.qParam_right_inv one_ne_zero hq0 ▸ per.differentiableAt_cuspFunction one_ne_zero
    (UpperHalfPlane.mdifferentiableAt_iff.mp (hol ⟨_,hz⟩))

end OggCES.J0
