import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic

/-! # Periods of a root from the order of its power at a cusp -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Filter Function Set Complex
open scoped Topology Real

private theorem ratio_constant {s : Set ℂ} (hs : IsPreconnected s) {F G : ℂ → ℂ}
    (hf : ContinuousOn F s) (hg : ContinuousOn G s) (nz : ∀ z ∈ s, G z ≠ 0)
    {n : ℕ} (hn : 0 < n) (pow : ∀ z ∈ s, F z ^ n = G z ^ n)
    {z w : ℂ} (hz : z ∈ s) (hw : w ∈ s) : F z / G z = F w / G w := by
  let R := fun a ↦ F a / G a
  have fin : (R '' s).Finite := by
    apply (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨a, ha, rfl⟩
    apply (Polynomial.mem_nthRootsFinset hn 1).mpr
    simp [R, div_pow, pow a ha, pow_ne_zero _ (nz a ha)]
  have conn : IsPreconnected (R '' s) := hs.image R (hf.div hg nz)
  by_contra ne
  exact (conn.infinite_of_nontrivial ⟨R z, ⟨z, hz, rfl⟩, R w, ⟨w, hw, rfl⟩, ne⟩) fin

private theorem local_power_root {U : ℂ → ℂ} (hol : AnalyticAt ℂ U 0) (nz : U 0 ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ ∀ q, (V q)^n = U q := by
  let V := fun q ↦ U 0 ^ ((n : ℂ)⁻¹) * ((U q / U 0) ^ ((n : ℂ)⁻¹))
  refine ⟨V, ?_, ?_⟩
  · have d := hol.div analyticAt_const nz
    exact analyticAt_const.mul (d.cpow analyticAt_const (by simp [nz]))
  · intro q
    change (_ * _) ^ n = _
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hn.ne', Complex.cpow_nat_inv_pow _ hn.ne']
    field_simp

private theorem q_period {h : ℝ} (hh : 0 < h) : Periodic (Periodic.qParam h) (h : ℂ) := by
  intro z
  unfold Periodic.qParam
  rw [mul_add, add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hh.ne' : (h : ℂ) ≠ 0)]
  exact Complex.exp_periodic _

/-- If the power of a nonvanishing continuous function has period h and has cusp order
divisible by n in that parameter, the function itself has period h on the upper half-plane. -/
theorem root_period_of_cusp_order {F : ℂ → ℂ} {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) (k : ℤ)
    (cont : ContinuousOn F {z | 0 < z.im}) (nz : ∀ z : ℂ, 0 < z.im → F z ≠ 0)
    (period : Periodic (F^n) (h : ℂ)) (mer : MeromorphicAt (Periodic.cuspFunction h (F^n)) 0)
    (ord : meromorphicOrderAt (Periodic.cuspFunction h (F^n)) 0 = (((n : ℤ)*k : ℤ) : WithTop ℤ)) :
    ∀ z : ℂ, 0 < z.im → F (z+h) = F z := by
  obtain ⟨U, hu, nu, germ⟩ := (meromorphicOrderAt_eq_int_iff mer).mp ord
  obtain ⟨V, hv, power⟩ := local_power_root hu nu hn
  let q := Periodic.qParam h
  let S (z : ℂ) := (q z)^k * V (q z)
  have tq : Tendsto q (comap Complex.im atTop) (𝓝[≠] 0) := Periodic.qParam_tendsto hh
  have tail : ∀ᶠ z in comap Complex.im atTop, ContinuousAt S z ∧ (S z)^n = (F z)^n := by
    filter_upwards [tq.eventually germ, (tq.mono_right nhdsWithin_le_nhds).eventually hv.eventually_analyticAt] with z gz vz
    have cq : ContinuousAt q z := Periodic.continuous_qParam.continuousAt
    refine ⟨(cq.zpow₀ k (Or.inl (Periodic.qParam_ne_zero z))).mul (vz.continuousAt.comp cq), ?_⟩
    change (q z ^ k * V (q z))^n = _
    rw [mul_pow, power]
    have atq := Periodic.eq_cuspFunction hh.ne' period z
    change Periodic.cuspFunction h (F^n) (q z) = (F z)^n at atq
    rw [← atq, gz, sub_zero, smul_eq_mul, mul_comm (n : ℤ) k, _root_.zpow_mul, zpow_natCast]
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Filter.eventually_comap.mp tail)
  let b := max B 0
  let s : Set ℂ := {z | b < z.im}
  have incl : s ⊆ {z : ℂ | 0 < z.im} := fun _ hz ↦ lt_of_le_of_lt (le_max_right B 0) hz
  have local_eq (z : ℂ) (hz : z ∈ s) : ContinuousAt S z ∧ (S z)^n = (F z)^n :=
    hB z.im ((le_max_left B 0).trans (le_of_lt hz)) z rfl
  let w : ℂ := (b+1 : ℝ) * Complex.I
  have hw : w ∈ s := by change b < ((b+1 : ℝ) * Complex.I : ℂ).im; simp
  have hwh : w + h ∈ s := by simpa [s] using hw
  have cs : ContinuousOn S s := fun z hz ↦ (local_eq z hz).1.continuousWithinAt
  have ratio := ratio_constant (convex_halfSpace_im_gt b).isPreconnected cs (cont.mono incl)
    (fun z hz ↦ nz z (incl hz)) hn (fun z hz ↦ (local_eq z hz).2) hwh hw
  have sw : S (w+h) = S w := by simp only [S, q_period hh w, q]
  have neS : S w ≠ 0 := fun e ↦ (pow_ne_zero n (nz w (incl hw)))
    ((local_eq w hw).2.symm.trans (by simp [e, hn.ne']))
  rw [sw, div_eq_div_iff (nz _ (incl hwh)) (nz _ (incl hw))] at ratio
  have one : F (w+h) = F w := (mul_left_cancel₀ neS ratio).symm
  have ct : ContinuousOn (fun z : ℂ ↦ F (z+h)) {z | 0 < z.im} :=
    cont.comp (continuous_id.add continuous_const).continuousOn (fun z hz ↦ by simpa using hz)
  intro z hz
  have global_eq := ratio_constant (convex_halfSpace_im_gt 0).isPreconnected ct cont nz hn
    (fun t _ ↦ period t) hz (incl hw)
  change F (z+h)/F z = F (w+h)/F w at global_eq
  rw [one, div_self (nz _ (incl hw))] at global_eq
  simpa using (div_eq_iff (nz _ hz)).mp global_eq

end OggCES.J0.CubicDescent

