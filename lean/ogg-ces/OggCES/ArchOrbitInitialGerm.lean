import OggCES.ArchOrbitLocalCoordinates
import OggCES.ComplexLiftConstants
import OggCES.WeakOrbitDescent
import Mathlib.FieldTheory.Normal.Basic

/-! The actual initial Fourier germ for the same conjugated full-orbit
polynomial that factors locally at every point of the upper half-plane. -/

section
noncomputable section
namespace OggCES.J0.ArchConvergence
open UpperHalfPlane Filter Function Polynomial TraceCongruence WeakOrbit LaurentEvaluation
open scoped MatrixGroups Topology

/-- Any two complex embeddings of an algebraic extension of the rationals
are related by an automorphism of the complex field. -/
theorem embedding_automorphism {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (ι σ : K →ₐ[ℚ] ℂ) : ∃ s : ℂ ≃ₐ[ℚ] ℂ, ∀ x : K, s (ι x) = σ x := by
  let imb (v : K →ₐ[ℚ] ℂ) : K →ₐ[ℚ] CongruenceFourier.algebraicConstants :=
    v.codRestrict (CongruenceFourier.algebraicConstants.toSubalgebra)
      fun x ↦ mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom v)
  let a := imb ι
  let b := imb σ
  let e := a.equivFieldRange.symm.trans b.equivFieldRange
  let _ : IsAlgClosure ℚ CongruenceFourier.algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : Normal ℚ CongruenceFourier.algebraicConstants := IsAlgClosure.normal _ _
  let g := e.liftNormal CongruenceFourier.algebraicConstants
  obtain ⟨s,es⟩ := CongruenceFourier.exists_complex_lift g
  refine ⟨s,fun x ↦ ?_⟩
  have eg : g (a x) = b x := by
    have h := e.liftNormal_commutes CongruenceFourier.algebraicConstants (a.equivFieldRange x)
    simpa [g,e] using h
  exact (es (a x)).trans (congrArg Subtype.val eg)

private theorem regular_eval {u : Series} {q b : ℂ} (h : HasSum (fun n : ℕ ↦ u.coeff n*q^n) b) :
    Evaluates (u : LaurentSeries ℂ) q b := by
  apply (Int.ofNat_injective.hasSum_iff _).mp
  · exact h.congr_fun fun n ↦ by simp [PowerSeries.coeff_coe]
  · intro i hi
    have ni : i < 0 := by
      by_contra! pos
      exact hi ⟨i.toNat,Int.toNat_of_nonneg pos⟩
    simp [PowerSeries.coeff_coe,ni]

/-- The conjugate Fourier series near infinity satisfies the conjugate of the
original full-orbit polynomial, with the specified original complex coefficients. -/
theorem conjugate_fourier_germ {Γ : Subgroup SL(2,ℤ)} [Γ.FiniteIndex]
    {w : SL(2,ℤ) → ℕ} {f : ℍ → ℂ} (hf : f ∈ weakForms Γ 0 w)
    {h : ℕ} (hh : 0 < h) {a : ℕ → ℂ} (expan : Expansion h a f)
    (P : ℂ[X][X]) (hm : P.Monic)
    (orbit : letI := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
      ∀ z : ℍ, P.map (evalRingHom (analyticJ z)) = ∏ i : SL(2,ℤ) ⧸ Γ, (X-C (branch Γ f i z)))
    (s : ℂ ≃+* ℂ) :
    let u : Series := PowerSeries.mk (s ∘ a)
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ (diskSum u) (Metric.ball 0 r) ∧
      ∀ z : ℍ, ‖Periodic.qParam h z‖ < r →
        HasSum (fun n : ℕ ↦ s (a n) * (Periodic.qParam h z)^n) (diskSum u (Periodic.qParam h z)) ∧
        ((P.map (mapRingHom s.toRingHom)).map (evalRingHom (analyticJ z))).IsRoot (diskSum u (Periodic.qParam h z)) := by
  classical
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H := Γ)
  have root (z : ℍ) : (P.map (evalRingHom (analyticJ z))).eval (f z) = 0 := by
    rw [orbit,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : SL(2,ℤ) ⧸ Γ))
    simp [branch_mk hf.2.1]
  have ev : LaurentDescent.eval₂vars (jAtWidth ℂ h hh) (fourier a) P = 0 := by
    apply OrbitReciprocity.eq_of_evaluates hh (f := fun _ ↦ 0) _ (fun z ↦ by simp [Evaluates])
    intro z
    simpa only [root] using LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _)
      (evaluate_j hh z) (evaluates_fourier expan z) P
  let Q := P.map (mapRingHom s.toRingHom)
  let u : Series := PowerSeries.mk (s ∘ a)
  have mapped : LaurentEquation.change s.toRingHom (fourier a) = fourier (s ∘ a) := by
    ext i
    simp only [LaurentEquation.change_coeff,WeakOrbit.fourier,PowerSeries.coeff_coe,PowerSeries.coeff_mk,comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe]
    split_ifs <;> simp
  have eqn := congrArg (LaurentEquation.change s.toRingHom) ev
  rw [LaurentEquation.change_eval,change_j,mapped,map_zero] at eqn
  obtain ⟨r,hr,an,sum⟩ := analytic_sum (j_equation_converges hh Q (hm.map _) eqn)
  refine ⟨r,hr,an,fun z hz ↦ ?_⟩
  have su := sum (Periodic.qParam h z) hz
  have point := LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _) (evaluate_j hh z) (regular_eval su) Q
  rw [eqn] at point
  exact ⟨by simpa only [PowerSeries.coeff_mk,comp_apply] using su,point.unique (by simp)⟩

end OggCES.J0.ArchConvergence
