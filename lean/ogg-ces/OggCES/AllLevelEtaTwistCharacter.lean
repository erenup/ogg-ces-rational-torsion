import OggCES.AllLevelEtaTwist
import OggCES.ShiftedPairCDT
import OggCES.DyadicEtaTwistSlash

/-! # The actual octic multiplier of a weight-zero cubic eta twist -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function Filter UpperHalfPlane ModularGroup ModularForm CongruenceFourier CongruenceSubgroup
  CubicCharacter DyadicCohomology PadicDisc TernaryUnits
open scoped Topology Manifold MatrixGroups

private theorem eighth_eta_product (N : ℕ) (c : ℕ → ℤ) : (etaTwist N c)^8 = etaProduct N (fun d ↦ 24*c d) := by
  funext z
  change (∏ d ∈ N.divisors, eta ((d:ℂ)*z) ^ (3*c d))^8 = _
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro d _
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring

set_option maxHeartbeats 650000 in
theorem etaTwist_character_exists {N : ℕ} (c : ℕ → ℤ) (weight : ∑ d ∈ N.divisors, c d = 0) :
    ∃ χ : Gamma0 N →* rootsOfUnity 8 ℂ, ∀ (g : Gamma0 N) (z : ℍ),
      etaTwist N c (g.val • z) = ((χ g : ℂˣ) : ℂ) * etaTwist N c z := by
  let R := etaTwist N c ∘ ofComplex
  have an (z : ℍ) : AnalyticAt ℂ R (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (etaProduct_holomorphic N _)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have normal : MeromorphicNFOn R {z : ℂ | 0 < z.im} := fun u hu ↦ (an ⟨u,hu⟩).meromorphicNFAt
  have inv (g : Gamma0 N) (z : ℍ) : (R^8) ((g.val • z : ℍ) : ℂ) = (R^8) z := by
    change ((etaTwist N c ∘ ofComplex) ((g.val • z : ℍ) : ℂ))^8 = ((etaTwist N c ∘ ofComplex) (z : ℂ))^8
    rw [comp_apply, comp_apply, ofComplex_apply, ofComplex_apply]
    change ((etaTwist N c)^8) (g.val • z) = ((etaTwist N c)^8) z
    rw [eighth_eta_product]
    exact etaProduct_invariant N (fun d ↦ 24*c d) (by rw [← Finset.mul_sum, weight, mul_zero]) (fun d ↦ ⟨c d,rfl⟩) g.val g.property z
  have nz (z : ℍ) : R z ≠ 0 := by
    change etaTwist N c (ofComplex (z : ℂ)) ≠ 0
    rw [ofComplex_apply]
    exact etaProduct_ne_zero N _ z
  obtain ⟨χ, trans, _, _⟩ := meromorphicRoot_character (Γ := Gamma0 N) (by decide : 0 < 8)
    normal (fun _ ↦ Filter.EventuallyEq.rfl) ⟨⟨Complex.I, by simp⟩, nz _⟩ inv
  exact ⟨χ, fun g z ↦ by simpa [R] using trans g z⟩

def etaTwistMultiplier {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    Gamma0 N →* rootsOfUnity 8 ℂ := (etaTwist_character_exists c w).choose

theorem etaTwist_transform_all {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) (g : Gamma0 N) (z : ℍ) :
    etaTwist N c (g.val • z) = ((etaTwistMultiplier c w g : ℂˣ) : ℂ) * etaTwist N c z :=
  (etaTwist_character_exists c w).choose_spec g z

theorem etaTwistMultiplier_translation {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ((etaTwistMultiplier c w (translation N) : ℂˣ) : ℂ) = RationalTranslation.phase 8 ^ twistOrder N c := by
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply mul_right_cancel₀ (etaProduct_ne_zero N (fun d ↦ 3*c d) z)
  change ((etaTwistMultiplier c w (translation N) : ℂˣ) : ℂ) * etaTwist N c z = _ * etaTwist N c z
  rw [← etaTwist_transform_all]
  change etaTwist N c (T • z) = _ * etaTwist N c z
  rw [etaTwist_values, etaTwist_values, modular_T_smul]
  have a : Periodic.qParam 8 ((1:ℝ) +ᵥ z : ℍ) = RationalTranslation.phase 8 * Periodic.qParam 8 z := by
    simpa using shift_qParam (by decide : 0 < 8) one_pos 1 z
  have e : RationalTranslation.phase 1 = 1 := by simpa using (RationalTranslation.phase_primitive one_pos).pow_eq_one
  have b : Periodic.qParam 1 ((1:ℝ) +ᵥ z : ℍ) = Periodic.qParam 1 z := by
    simpa [e] using shift_qParam one_pos one_pos 1 z
  rw [a, b, mul_zpow, mul_assoc]

theorem etaTwistMultiplier_at_fixed_point {N : ℕ} (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (g : Gamma0 N) {z : ℍ} (fixed : g.val • z = z) : etaTwistMultiplier c w g = 1 := by
  apply Subtype.ext
  apply Units.ext
  apply mul_right_cancel₀ (etaProduct_ne_zero N (fun d ↦ 3*c d) z)
  change ((etaTwistMultiplier c w g : ℂˣ) : ℂ) * etaTwist N c z = 1 * etaTwist N c z
  rw [← etaTwist_transform_all, fixed, one_mul]

theorem etaTwistMultiplier_congruence {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : Gamma0 N, g.val ∈ Gamma m → etaTwistMultiplier c w g = 1 := by
  obtain ⟨⟨m, mp, inv⟩, _, _⟩ := etaTwist_congruence_all np c w
  refine ⟨m, mp, fun g hg ↦ ?_⟩
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply Subtype.ext
  apply Units.ext
  apply mul_right_cancel₀ (etaProduct_ne_zero N (fun d ↦ 3*c d) z)
  change ((etaTwistMultiplier c w g : ℂˣ) : ℂ) * etaTwist N c z = 1 * etaTwist N c z
  rw [← etaTwist_transform_all, one_mul]
  simpa [SL_slash_apply] using congrFun (inv g.val hg) z

end OggCES.J0.DyadicCharacter

