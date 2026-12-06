module

public import OggCES.FiniteAnalyticPoles

/-! Clearing all interior poles using one complex polynomial in j. A further
zero at every nonanalytic point also clears any exceptional assigned value.
The resulting equation holds pointwise on the entire upper half plane. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.AnalyticPoles
open Polynomial Function Filter UpperHalfPlane ModularForm TraceCongruence
open scoped Topology MatrixGroups Manifold

private theorem analytic_of_order_pos {F : ℂ → ℂ} {x : ℂ} (mer : MeromorphicAt F x)
    (pos : 0 < meromorphicOrderAt F x) (van : F x = 0) : AnalyticAt ℂ F x := by
  have normal : AnalyticAt ℂ (toMeromorphicNFAt F x) x :=
    mer.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp pos.le
  apply normal.congr
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE mer.eq_nhdsNE_toMeromorphicNFAt.symm
  rw [van]
  exact not_ne_iff.mp fun ne ↦ pos.ne' (mer.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mpr ne)

private theorem mul_holomorphic {f : ℍ → ℂ} (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (S : Finset ℂ) (M : ℕ) (inc : ∀ z : ℍ, ¬AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ) → analyticJ z ∈ S)
    (bound : ∀ z : ℍ, ((-(M:ℤ)) : WithTop ℤ) ≤ order f z) :
    ∃ p : ℂ[X], p ≠ 0 ∧ MDiff (fun z : ℍ ↦ p.eval (analyticJ z) * f z) := by
  classical
  let D : ℂ[X] := ∏ a ∈ S, (X - C a)
  have nz : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ X_sub_C_ne_zero a
  let p := D^(M+1)
  refine ⟨p,pow_ne_zero _ nz,?_⟩
  let B := D.eval ∘ analyticJ ∘ ofComplex
  let F := B^(M+1) * (f ∘ ofComplex)
  have val (z : ℍ) : F z = p.eval (analyticJ z)*f z := by simp [F,B,p]
  have an (z : ℍ) : AnalyticAt ℂ F (z:ℂ) := by
    have hJ := (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have hB : AnalyticAt ℂ B (z:ℂ) := (D.differentiable.analyticAt _).comp hJ
    by_cases hf : AnalyticAt ℂ (f ∘ ofComplex) (z:ℂ)
    · exact (hB.pow _).mul hf
    have bz : B z = 0 := by
      simp only [B,comp_apply,ofComplex_apply,D,eval_prod]
      exact Finset.prod_eq_zero (inc z hf) (by simp)
    have hp : 0 < meromorphicOrderAt B (z:ℂ) := (tendsto_zero_iff_meromorphicOrderAt_pos hB.meromorphicAt).mp
      (bz ▸ hB.continuousAt.continuousWithinAt)
    have h1 : (1 : WithTop ℤ) ≤ meromorphicOrderAt B (z:ℂ) := by
      cases he : meromorphicOrderAt B (z:ℂ) with
      | top => exact le_top
      | coe n => rw [he] at hp; exact_mod_cast (show 1 ≤ n by exact Int.add_one_le_iff.mpr (by exact_mod_cast hp))
    have pow (n : ℕ) : (n:WithTop ℤ) ≤ meromorphicOrderAt (B^n) (z:ℂ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,meromorphicOrderAt_mul (hB.pow _).meromorphicAt hB.meromorphicAt,Nat.cast_succ]
        exact add_le_add ih h1
    apply analytic_of_order_pos ((hB.pow _).meromorphicAt.mul (mer z))
    · rw [meromorphicOrderAt_mul (hB.pow _).meromorphicAt (mer z)]
      apply lt_of_lt_of_le _ (add_le_add (pow (M+1)) (bound z))
      exact_mod_cast (show (0:ℤ) < (M+1:ℕ) + (-(M:ℤ)) by omega)
    · simp [bz]
  have hol : MDiff (fun z : ℍ ↦ F z) := fun z ↦ (an z).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z)
  exact (funext val) ▸ hol

theorem cleared_weakForm {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    {w : SL(2,ℤ) → ℕ} (hw : ∀ g, 0 < w g) (cus : ∀ g : SL(2,ℤ), MeromorphicInParameter (w g) (f ∣[(0:ℤ)] g)) :
    ∃ p : ℂ[X], p ≠ 0 ∧ (fun z : ℍ ↦ p.eval (analyticJ z)*f z) ∈ weakForms Γ 0 w := by
  classical
  have ct (g : SL(2,ℤ)) : ∃ v : ℕ, 0 < v ∧ MeromorphicInParameter v (f ∣[(0:ℤ)] g) := ⟨w g,hw g,cus g⟩
  let S := (finite_nonanalytic_j inv mer ct).toFinset
  obtain ⟨_,M,bd⟩ := finite_support_and_bound inv mer ct
  obtain ⟨p,np,hp⟩ := mul_holomorphic mer S M
    (fun z hz ↦ (finite_nonanalytic_j inv mer ct).mem_toFinset.mpr ⟨z,hz,rfl⟩) (fun z ↦ (bd z).2)
  refine ⟨p,np,hp,fun g hg ↦ ?_,fun g ↦ ?_⟩
  · ext z
    have e := congrFun (inv g hg) z
    simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one] at e ⊢
    rw [analyticJ_invariant,e]
  · have jp : MeromorphicInParameter 1 analyticJ := ⟨fun q ↦ analyticJUnit q / q,
      analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt,fun z ↦ by simpa using analyticJ_eq_unit_div_q z⟩
    obtain ⟨J,jm,jv⟩ := jp.of_dvd (hw g) (one_dvd _)
    obtain ⟨Y,ym,yv⟩ := cus g
    refine ⟨fun q ↦ p.eval (J q)*Y q,(polynomial_eval_meromorphicAt_zero p jm).mul ym,fun z ↦ ?_⟩
    simp only [SL_slash_apply,neg_zero,zpow_zero,mul_one]
    rw [analyticJ_invariant,jv]
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using
      congrArg (p.eval (J (Periodic.qParam (w g) z))*·) (yv z)

/-- Every meromorphic modular function with a finite-index invariance group
and meromorphic cusps satisfies an honest nonzero bivariate equation in j,
even with arbitrary complex coefficients and arbitrary interior poles. -/
theorem meromorphic_equation {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (inv : ∀ g ∈ Γ, f ∣[(0:ℤ)] g = f) (mer : ∀ z : ℍ, MeromorphicAt (f ∘ ofComplex) (z:ℂ))
    (cus : ∀ g : SL(2,ℤ), ∃ w : ℕ, 0 < w ∧ MeromorphicInParameter w (f ∣[(0:ℤ)] g)) :
    ∃ P : ℂ[X][X], P ≠ 0 ∧ ∀ z : ℍ, (P.map (evalRingHom (analyticJ z))).eval (f z) = 0 := by
  classical
  choose w hw pw using cus
  obtain ⟨p,np,hf⟩ := cleared_weakForm inv mer hw pw
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  let F (z : ℍ) := p.eval (analyticJ z)*f z
  obtain ⟨Q,mon,orbit⟩ := WeakOrbit.analytic_orbit_equation hw hf
  have rel (z : ℍ) : (Q.map (evalRingHom (analyticJ z))).eval (F z) = 0 := by
    rw [orbit,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ))
    simp [WeakOrbit.branch_mk hf.2.1,F]
  refine ⟨Q.comp (C p * X),?_,fun z ↦ ?_⟩
  · intro eqn
    rcases comp_eq_zero_iff.mp eqn with h | ⟨_,h⟩
    · exact mon.ne_zero h
    · have h1 := congrArg (fun T : ℂ[X][X] ↦ T.coeff 1) h
      simp [np] at h1
  · simpa [Polynomial.map_comp,Polynomial.eval_comp,F] using rel z

end OggCES.J0.AnalyticPoles
