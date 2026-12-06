module
public import OggCES.CuspRamification
public import OggCES.WeakOrbitPolynomial
public import OggCES.WohlfahrtWidth

/-! Meromorphic expansions of every weak orbit branch at a prescribed
multiple of its geometric cusp widths. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open J0 J0.TraceCongruence Filter Metric Function UpperHalfPlane ModularForm
open scoped MatrixGroups Topology Manifold

theorem qParam_power_at_width {a n : ℕ} (ha : 0<a) (hn : 0<n) (z : ℍ) :
    Periodic.qParam (a*n:ℕ) z ^ n = Periodic.qParam a z := by
  simp only [Periodic.qParam, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.exp_natCast_mul]
  congr 1
  have ac : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem exists_qParam_eq {h : ℕ} (hh : 0<h) {q : ℂ} (hq : ‖q‖ < 1) (nq : q ≠ 0) :
    ∃ z : ℍ, Periodic.qParam h z = q := by
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  exact ⟨⟨Periodic.invQParam h q,Periodic.im_invQParam_pos_of_norm_lt_one hr hq nq⟩,
    Periodic.qParam_right_inv hr.ne' nq⟩

theorem cusp_regular_at_period {h w : ℕ} (hh : 0<h) (hw : 0<w) {f : ℍ → ℂ}
    (hol : MDiff f) (period : Periodic (f ∘ ofComplex) (h:ℝ))
    (mer : MeromorphicInParameter w f) : MeromorphicAt (cuspFunction h f) 0 := by
  have hr : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have big := mer.of_dvd (Nat.mul_pos hh hw) (dvd_mul_left w h)
  obtain ⟨B,mb,values⟩ := big
  have near : B =ᶠ[𝓝[≠] 0] fun q ↦ cuspFunction h f (q^w) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos)] with q nq small
    obtain ⟨z,hz⟩ := exists_qParam_eq (Nat.mul_pos hh hw) (mem_ball_zero_iff.mp small) nq
    rw [← hz,← values,qParam_power_at_width hh hw,eq_cuspFunction z hr period]
  apply meromorphicAt_of_comp_power hw _ ((MeromorphicAt.meromorphicAt_congr near).mp mb)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) one_pos)] with q nq small
  obtain ⟨z,hz⟩ := exists_qParam_eq hh (mem_ball_zero_iff.mp small) nq
  exact hz ▸ period.differentiableAt_cuspFunction hr (UpperHalfPlane.mdifferentiableAt_iff.mp (hol z))

theorem orbit_period_of_width {Γ : Subgroup SL(2,ℤ)} {h : ℕ} (width : cuspWidth Γ ∣ h)
    {k : ℤ} {f : ℍ → ℂ} (inv : ∀ g ∈ Γ, f ∣[k] g = f) (g : SL(2,ℤ)) :
    Periodic ((f ∣[k] g) ∘ ofComplex) (h:ℝ) := by
  have trans := (width_dvd_iff Γ h).mp width g
  have e := congrArg (fun F : ℍ → ℂ ↦ F ∣[k] g) (inv _ trans)
  have slash : (f ∣[k] g) ∣[k] (ModularGroup.T^(h:ℤ)) = f ∣[k] g := by
    simpa only [zpow_natCast,← SlashAction.slash_mul,mul_assoc,inv_mul_cancel,mul_one] using e
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro z
  have hz := (ModularForm.slash_action_eq'_iff _ _ _ _).mp (congrFun slash z)
  rw [modular_T_zpow_smul] at hz
  simp only [ModularGroup.coe_T_zpow] at hz
  change (f ∣[k] g) (((h:ℤ):ℝ) +ᵥ z) =
    (((0:ℤ):ℂ)*z+((1:ℤ):ℂ))^k * (f ∣[k] g) z at hz
  simpa using hz

theorem weak_branch_common_width {Γ : Subgroup SL(2,ℤ)} {h : ℕ} (hh : 0<h)
    (width : cuspWidth Γ ∣ h) {w : SL(2,ℤ) → ℕ} {k : ℤ} {f : ℍ → ℂ}
    (wp : ∀ g, 0<w g) (good : f ∈ weakForms Γ k w) (g : SL(2,ℤ)) :
    MeromorphicInParameter h (f ∣[k] g) := by
  have per := orbit_period_of_width width good.2.1 g
  exact meromorphicInParameter_of_cuspFunction hh per (cusp_regular_at_period hh (wp g)
    (good.1.slash k (g : GL (Fin 2) ℝ)) per (good.2.2 g))

end OggCES.CDT
