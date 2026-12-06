module

public import OggCES.RootDenominators
public import OggCES.EtaCoefficients
public import Mathlib.Analysis.Meromorphic.NormalForm

/-! Laurent coefficients of an actual meromorphic root in a common cusp parameter. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.RootExpansion

open PowerSeries Filter
open scoped Topology

theorem taylorAtZero_pow {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) (n : ℕ) :
    taylorAtZero (U^n) = (taylorAtZero U)^n := by
  induction n with
  | zero => simp [taylorAtZero_one]
  | succ n ih => rw [pow_succ, pow_succ, taylorAtZero_mul (hU.pow n) hU, ih]

/-- For a meromorphic root Y in a common cusp parameter q, compute its order t,
its leading coefficient c and the coefficient field of its normalized Taylor
series. The input specifies only the Laurent expansion of the radicand. -/
theorem root_laurent {K : Type*} [Field K] [CharZero K] (ι : K →+* ℂ)
    {n : ℕ} (hn : 0 < n) {Y A : ℂ → ℂ} (mer : MeromorphicAt Y 0)
    (hA : AnalyticAt ℂ A 0) (h₁ : A 0 = 1) (b : ℤ) (a : K) (ha : a ≠ 0)
    (p : PowerSeries K) (hp : map ι p = taylorAtZero A)
    (radicand : Y^n =ᶠ[𝓝[≠] 0] fun q ↦ q^b * ι a * A q) :
    ∃ (t : ℤ) (c : ℂ) (U : ℂ → ℂ) (S : PowerSeries K),
      (n : ℤ)*t = b ∧ c^n = ι a ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      (Y =ᶠ[𝓝[≠] 0] fun q ↦ q^t * c * U q) ∧ map ι S = taylorAtZero U ∧ S^n = p := by
  have a0 : ι a ≠ 0 := (map_ne_zero ι).mpr ha
  have hnz : meromorphicOrderAt Y 0 ≠ ⊤ := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer).mpr
    have nz := hA.continuousAt.eventually_ne (h₁ ▸ one_ne_zero)
    filter_upwards [radicand, nz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q eqn nz q0
    have base := mul_ne_zero (mul_ne_zero (zpow_ne_zero b q0) a0) nz
    exact fun h ↦ base (eqn.symm.trans (by simp [h,hn.ne']))
  let t := (meromorphicOrderAt Y 0).untop₀
  obtain ⟨V,hV,V0,ev⟩ := (meromorphicOrderAt_ne_top_iff mer).mp hnz
  have yv : Y =ᶠ[𝓝[≠] 0] fun q ↦ q^t * V q := by simpa [t, smul_eq_mul] using ev
  have ob : meromorphicOrderAt (Y^n) 0 = (b : WithTop ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff (mer.pow n)).mpr
    exact ⟨fun q ↦ ι a * A q, analyticAt_const.mul hA, by simp [h₁,a0], by
      filter_upwards [radicand] with q eqn
      simpa [mul_assoc,smul_eq_mul] using eqn⟩
  have ot : (n : ℤ)*t = b := by
    rw [meromorphicOrderAt_pow mer, ← WithTop.coe_untop₀_of_ne_top hnz] at ob
    exact_mod_cast ob
  have vpow : V^n =ᶠ[𝓝[≠] 0] fun q ↦ ι a * A q := by
    filter_upwards [yv,radicand,self_mem_nhdsWithin] with q val eqn q0
    change Y q^n = _ at eqn
    have e : (q^t)^n = q^b := by rw [← zpow_natCast, ← zpow_mul, mul_comm, ot]
    rw [val,mul_pow,e,mul_assoc] at eqn
    exact mul_left_cancel₀ (zpow_ne_zero b q0) eqn
  have ve := (((hV.pow n).meromorphicNFAt).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (analyticAt_const.mul hA).meromorphicNFAt).mp vpow
  have cp : V 0 ^ n = ι a := by simpa [h₁] using ve.eq_of_nhds
  let U := fun q ↦ V q / V 0
  have hU : AnalyticAt ℂ U 0 := hV.div analyticAt_const V0
  have U0 : U 0 = 1 := div_self V0
  have up : U^n =ᶠ[𝓝 0] A := by
    filter_upwards [ve] with q eqn
    change V q^n = ι a * A q at eqn
    change (V q / V 0)^n = _
    rw [div_pow,cp,eqn,mul_div_cancel_left₀ _ a0]
  have cc (G : ℂ → ℂ) : constantCoeff (taylorAtZero G) = G 0 := by
    simp [← coeff_zero_eq_constantCoeff_apply,taylorAtZero]
  have p0 : constantCoeff p = 1 := by
    apply ι.injective
    simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_map, map_one] using
      (congrArg (coeff 0) hp).trans ((coeff_zero_eq_constantCoeff_apply _).trans ((cc A).trans h₁))
  obtain ⟨S, _, sp, sU⟩ := RootDenominators.normalized_root_descends ι hn p (taylorAtZero U) p0
    ((cc U).trans U0) (by rw [← taylorAtZero_pow hU, taylorAtZero_congr up, hp])
  refine ⟨t,V 0,U,S,ot,cp,hU,U0,?_,sU,sp⟩
  filter_upwards [yv] with q val
  rw [val]
  dsimp [U]
  field_simp

end OggCES.J0.RootExpansion
