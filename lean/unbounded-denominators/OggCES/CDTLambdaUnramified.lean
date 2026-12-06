module
public import OggCES.CDTLambdaJ

/-! # Local degree of the analytic modular lambda function -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CDTLambdaCoordinate

open UpperHalfPlane Function Filter
open scoped Topology

private theorem simple_inner {g J H V : ℂ → ℂ} {a : ℂ} {k : ℕ} (pos : 0 < k)
    (hg : AnalyticAt ℂ g a) (hh : AnalyticAt ℂ H (g a)) (hv : AnalyticAt ℂ V a)
    (vn : V a ≠ 0) (eqn : J =ᶠ[𝓝 a] ((H ∘ g)^k * V)) (order : analyticOrderNatAt J a = k) :
    analyticOrderNatAt (fun w ↦ g w-g a) a = 1 := by
  rw [analyticOrderNatAt,analyticOrderAt_congr eqn,analyticOrderAt_mul ((hh.comp hg).pow k) hv,
    hv.analyticOrderAt_eq_zero.mpr vn,add_zero,analyticOrderAt_pow (hh.comp hg),
    hh.analyticOrderAt_comp hg] at order
  simp only [nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast] at order
  have both : (analyticOrderAt H (g a)).toNat * (analyticOrderAt (fun w ↦ g w-g a) a).toNat = 1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    simpa [mul_assoc] using order
  exact Nat.dvd_one.mp ⟨_,by simpa [mul_comm,analyticOrderNatAt] using both.symm⟩

theorem lambda_local_multiplicity (z : ℍ) :
    analyticOrderNatAt (fun w : ℂ ↦ lambda (ofComplex w) - lambda z) (z:ℂ) = 1 := by
  let g := lambda ∘ ofComplex
  let j := fun w : ℂ ↦ analyticJ (ofComplex w) - analyticJ z
  have hg : AnalyticAt ℂ g (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp holomorphic_lambda).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have v : g (z:ℂ) = lambda z := by simp [g]
  let V := fun w : ℂ ↦ ((g w)^2 * (1-g w)^2)⁻¹
  have h0 (w : ℂ) : g w ≠ 0 := lambda_ne_zero _
  have h1 (w : ℂ) : 1-g w ≠ 0 := sub_ne_zero.mpr (lambda_ne_one _).symm
  have hn (w : ℂ) := mul_ne_zero (pow_ne_zero 2 (h0 w)) (pow_ne_zero 2 (h1 w))
  have hv : AnalyticAt ℂ V (z:ℂ) := ((hg.pow 2).mul ((analyticAt_const.sub hg).pow 2)).inv (hn _)
  have vn : V (z:ℂ) ≠ 0 := inv_ne_zero (hn _)
  have equal (w : ℂ) : legendreJ (g w) = analyticJ (ofComplex w) := legendreJ_lambda _
  have o := analyticJ_local_multiplicity z
  change analyticOrderNatAt j (z:ℂ) = _ at o
  change analyticOrderNatAt (fun w ↦ g w-lambda z) (z:ℂ) = 1
  rw [← v]
  split_ifs at o with zero special
  · let H := fun t : ℂ ↦ 1-t+t^2
    have hh : AnalyticAt ℂ H (g z) := (analyticAt_const.sub analyticAt_id).add (analyticAt_id.pow 2)
    apply simple_inner (k := 3) (J := j) (V := fun w ↦ 256*V w) (by decide) hg hh
      (analyticAt_const.mul hv) (mul_ne_zero (by norm_num) vn) _ o
    filter_upwards with w
    simp [j,zero,← equal,H,V,legendreJ,div_eq_mul_inv]
    ring
  · let H := fun t : ℂ ↦ (t+1)*(t-2)*(2*t-1)
    have hh : AnalyticAt ℂ H (g z) := ((analyticAt_id.add analyticAt_const).mul
      (analyticAt_id.sub analyticAt_const)).mul ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)
    apply simple_inner (k := 2) (J := j) (V := fun w ↦ 64*V w) (by decide) hg hh
      (analyticAt_const.mul hv) (mul_ne_zero (by norm_num) vn) _ o
    filter_upwards with w
    simp only [j,special,← equal,legendreJ,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,H,V,← div_eq_mul_inv]
    field_simp [hn w,h0 w,h1 w]
    ring
  · let H := fun t : ℂ ↦ legendreJ t-analyticJ z
    have hh : AnalyticAt ℂ H (g z) := ((analyticAt_const.mul
      (((analyticAt_const.sub analyticAt_id).add (analyticAt_id.pow 2)).pow 3)).div
      ((analyticAt_id.pow 2).mul ((analyticAt_const.sub analyticAt_id).pow 2)) (hn _)).sub analyticAt_const
    apply simple_inner (k := 1) (J := j) (V := fun _ ↦ 1) (by decide) hg hh
      analyticAt_const one_ne_zero _ o
    filter_upwards with w
    simp [j,H,equal]

/-- The lambda coordinate has a nonzero complex derivative at every interior point. -/
theorem deriv_lambda_ne_zero (z : ℍ) : deriv (lambda ∘ ofComplex) (z:ℂ) ≠ 0 := by
  let g := lambda ∘ ofComplex
  have hg : AnalyticAt ℂ g (z:ℂ) := (UpperHalfPlane.mdifferentiable_iff.mp holomorphic_lambda).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have o := lambda_local_multiplicity z
  let h := fun w : ℂ ↦ g w - lambda z
  have ha : AnalyticAt ℂ h (z:ℂ) := hg.sub analyticAt_const
  have hz : h (z:ℂ) = 0 := by simp [g,h]
  change (analyticOrderAt h (z:ℂ)).toNat = 1 at o
  have one := (ENat.toNat_eq_iff (by decide : (1:ℕ) ≠ 0)).mp o
  intro dz
  have zero : deriv h (z:ℂ) = 0 := by simpa [h,deriv_sub_const,g,Function.comp_def] using dz
  have two : 2 ≤ analyticOrderAt h (z:ℂ) := (analyticOrderAt_deriv_ge_iff ha hz (n := 1)).mp
    (Order.one_le_iff_ne_zero.mpr (ha.deriv.analyticOrderAt_ne_zero.mpr zero))
  rw [one] at two
  exact (by decide : ¬ (2:ℕ∞) ≤ 1) two

end OggCES.J0.CDTLambdaCoordinate

