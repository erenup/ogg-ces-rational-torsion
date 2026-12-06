import OggCES.CDTIntegerTheorem
import OggCES.IntegerRootCDT
import OggCES.CDTCommonCusp

/-! # Congruence of a holomorphic radical with an integral Laurent expansion -/

noncomputable section
namespace OggCES.J0.PadicDisc
open Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceSubgroup
open scoped Topology Manifold MatrixGroups

/-- A specified holomorphic root of a congruence modular function has a
finite-index stabilizer and is weakly holomorphic at each of its cusps. -/
theorem weak_data_of_holomorphic_power {n : ℕ} (pos : 0 < n) {F : ℍ → ℂ}
    (hol : MDiff F) (nonzero : ∃ z, F z ≠ 0)
    (base : IsCongruenceMeromorphicFunction (F^n)) :
    ∃ (H : Subgroup SL(2,ℤ)) (v : SL(2,ℤ) → ℕ), H.FiniteIndex ∧
      (∀ g, 0 < v g) ∧ F ∈ weakForms H 0 v := by
  obtain ⟨⟨M, mp, fix⟩, _, cusps⟩ := base
  let : NeZero M := ⟨mp.ne'⟩
  let R := F ∘ ofComplex
  have analytic (z : ℍ) : AnalyticAt ℂ R (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have normal : MeromorphicNFOn R {z : ℂ | 0 < z.im} := fun z hz ↦ (analytic ⟨z,hz⟩).meromorphicNFAt
  have eqn : (fun z : ℍ ↦ (R^n) (z : ℂ)) = F^n := by ext z; simp [R]
  have inv (g : Gamma M) (z : ℍ) : (R^n) ((g.val • z : ℍ) : ℂ) = (R^n) z := by
    simpa [R, SL_slash_apply] using congrFun (fix g.val g.property) z
  obtain ⟨χ, trans, fi, _⟩ := meromorphicRoot_character (Γ := Gamma M) pos normal
    (fun _ ↦ Filter.EventuallyEq.rfl) (by simpa [R] using nonzero) inv
  let H := χ.ker.map (Gamma M).subtype
  have index : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp fi) (Subgroup.finiteIndex_iff.mp inferInstance)
  have stable (a) (ha : a ∈ H) (z : ℍ) : R ((a • z : ℍ) : ℂ) = R z := by
    obtain ⟨g, hg, rfl⟩ := ha
    simpa [show χ g = 1 from hg] using trans g z
  have atCusp := meromorphicRoot_at_all_cusps (f := R^n) pos normal (fun _ ↦ Filter.EventuallyEq.rfl)
    index stable (fun g ↦ by rw [eqn]; exact cusps g)
  choose v hv cv using atCusp
  refine ⟨H, v, index, hv, hol, fun a ha ↦ funext fun z ↦ ?_, fun g ↦ ?_⟩
  · simpa [SL_slash_apply, R] using stable a ha z
  · simpa [R] using cv g

/-- Integer CDT applies to the indicated root itself, including its Laurent
shift and normalization. The width may differ from the level of the radicand. -/
theorem congruence_of_integral_laurent_power {n w : ℕ} (pos : 0 < n) (wp : 0 < w) {F : ℍ → ℂ}
    (hol : MDiff F) (nonzero : ∃ z, F z ≠ 0) (base : IsCongruenceMeromorphicFunction (F^n))
    (t : ℤ) (U : ℂ → ℂ) (an : AnalyticAt ℂ U 0) (bound : ScaledIntegral (taylorAtZero U))
    (val : ∀ z : ℍ, F z = Periodic.qParam w z ^ t * U (Periodic.qParam w z)) :
    IsCongruenceMeromorphicFunction F := by
  obtain ⟨H, v, fi, posv, weak⟩ := weak_data_of_holomorphic_power pos hol nonzero base
  have per : Periodic (F ∘ ofComplex) (w:ℝ) := by
    apply OggCES.Compat.periodic_comp_ofComplex
    intro z
    rw [val, val z]
    have q : Periodic.qParam w ((w:ℝ) +ᵥ z : ℍ) = Periodic.qParam w z := by
      let c : ℂ := 2*Real.pi*Complex.I
      have nz : (w:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr wp.ne'
      change Complex.exp (c*((((w:ℝ)+ᵥz:ℍ):ℂ))/(w:ℝ)) = Complex.exp (c*z/(w:ℝ))
      rw [coe_vadd, mul_add, add_div, Complex.ofReal_natCast, mul_div_cancel_right₀ _ nz, Complex.exp_add]
      simp [c]
    rw [q]
  have germ : cuspFunction w F =ᶠ[𝓝[≠] 0] fun q ↦ q^t * U q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq near
    obtain ⟨z, rfl⟩ := CDT.exists_qParam_eq wp (mem_ball_zero_iff.mp near) (show q ≠ 0 from nq)
    rw [eq_cuspFunction z (by exact_mod_cast wp.ne') per, val]
  have cm := (IntegralClearingCriterion.ofIntegerCDT CDT.WeakFields.integerCDT).of_scaled_laurent
    fi posv weak wp per t U an bound germ trivial
  exact ⟨cm, fun z ↦ ((UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt, fun g ↦ ⟨v g, posv g, weak.2.2 g⟩⟩

end OggCES.J0.PadicDisc

