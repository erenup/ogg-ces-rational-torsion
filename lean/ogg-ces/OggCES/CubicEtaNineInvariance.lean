import OggCES.CuspRootPeriod
import OggCES.GammaZeroNineParabolics
import OggCES.CubicEtaNineCuspOrders
import OggCES.WohlfahrtWidth

/-! # Invariance of the level-nine eta quotient under Γ₀(9) -/

noncomputable section
namespace OggCES.J0.CubicDescent
open ModularForm UpperHalfPlane Function TernaryUnits Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups Manifold

theorem etaNine_product : etaNine = etaProduct 9 (fun d ↦ 3 * pair 1 9 d) := by
  funext z
  rw [pair_product (N := 9) (d := 1) (e := 9) (by decide) (by decide) 3 z]
  simp [etaNine]

theorem etaNine_holomorphic : MDiff etaNine := etaNine_product ▸ etaProduct_holomorphic 9 _

theorem etaNine_nonzero (z : ℍ) : etaNine z ≠ 0 := etaNine_product ▸ etaProduct_ne_zero 9 _ z

private theorem eighth_invariant (g : SL(2, ℤ)) (hg : g ∈ Gamma0 9) (z : ℍ) :
    etaNine (g • z)^8 = etaNine z^8 := by
  simp only [etaNine_eighth]
  apply etaProduct_invariant _ _ _ _ g hg z
  · rw [← Finset.mul_sum, pair_sum (by decide) (by decide), mul_zero]
  · exact fun d ↦ dvd_mul_right _ _

set_option maxHeartbeats 1200000 in
private theorem cusp_translate (g : SL(2, ℤ)) (z : ℍ) :
    etaNine (g • (T^(gammaZeroCuspWidth 9 g) • z)) = etaNine (g • z) := by
  let w := gammaZeroCuspWidth 9 g
  let F := (fun a : ℍ ↦ etaNine (g • a)) ∘ ofComplex
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd (by decide : 0 < 9) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 9))
  have df : MDiff (fun a : ℍ ↦ etaNine (g • a)) := etaNine_holomorphic.comp (mdifferentiable_smul (g := g)
    (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ); simp))
  let H := fun a : ℍ ↦ etaNine (g • a)^8
  have powers : F^8 = H ∘ ofComplex := by funext a; rfl
  have period : Periodic (F^8) ((w : ℝ) : ℂ) := by
    rw [powers]
    exact RationalUnit.cuspPeriod (H := fun a : ℍ ↦ etaNine a^8) (by decide : 0 < 9) eighth_invariant g
  obtain ⟨mer, ord⟩ := etaNine_eighth_cusp g
  have cusp_eq : Periodic.cuspFunction w (F^8) = cuspFunction w H := by rw [powers]; rfl
  let c := (cuspLevelDivisor 9 (by decide) g).val
  have order : ∃ k : ℤ, meromorphicOrderAt (Periodic.cuspFunction w (F^8)) 0 =
      ((8*k : ℤ) : WithTop ℤ) := by
    rw [cusp_eq]
    change meromorphicOrderAt (cuspFunction w H) 0 =
      ((if c = 1 then (8 : ℤ) else if c = 9 then -8 else 0) : WithTop ℤ) at ord
    by_cases h₁ : c = 1
    · exact ⟨1, by simpa [h₁] using ord⟩
    by_cases h₉ : c = 9
    · exact ⟨-1, by simpa [h₁, h₉] using ord⟩
    exact ⟨0, by simpa [h₁, h₉] using ord⟩
  obtain ⟨k, hk⟩ := order
  have fixed := root_period_of_cusp_order (F := F) (by exact_mod_cast hw : (0:ℝ) < w)
    (by decide : 0 < 8) k (UpperHalfPlane.mdifferentiable_iff.mp df).continuousOn
    (fun a _ ↦ etaNine_nonzero (g • ofComplex a)) period (cusp_eq.symm ▸ mer) hk z z.im_pos
  have co : ((T^w • z : ℍ) : ℂ) = z + ((w : ℝ) : ℂ) := by
    rw [← zpow_natCast T w, coe_T_zpow_smul_eq]
    simp
  simpa only [F, Function.comp_apply, ← co, ofComplex_apply] using fixed

/-- The quotient (η(z)/η(9z))³ is invariant under every element of Γ₀(9). -/
theorem etaNine_invariant (g : SL(2, ℤ)) (hg : g ∈ Gamma0 9) (z : ℍ) :
    etaNine (g • z) = etaNine z := by
  have bound : Gamma0 9 ≤ CDT.stabilizer etaNine := by
    apply gammaZero_nine_le_of_cusp_periods
    · intro v
      rw [SL_neg_smul, one_smul]
    · intro j v
      simpa only [mul_smul, smul_inv_smul] using cusp_translate j (j⁻¹ • v)
  exact bound hg z

end OggCES.J0.CubicDescent

