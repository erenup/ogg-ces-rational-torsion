import OggCES.Compat.UpperHalfPlanePeriod

import OggCES.TowerAnalyticRepresentatives
import OggCES.LaurentLinearDescent
import OggCES.GammaZeroTowerFixedField
import OggCES.OrbitTowerSlash

/-! Full modular invariance of the Fourier element implies a rational
function of j over the field of algebraic constants, even for generators
with poles and noncanonical values at these poles. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Filter Function UpperHalfPlane Polynomial TraceCongruence ModularForm LaurentEvaluation WeakOrbit
open scoped MatrixGroups Topology Polynomial Manifold

private theorem fixed_germ (i : TowerGenerator) (fixed : i.value ∈ slashFixed ⊤) (g : SL(2,ℤ)) (z : ℍ) :
    (fun t : ℂ ↦ i.f (g • ofComplex t)) =ᶠ[𝓝[≠] (z:ℂ)] i.f ∘ ofComplex := by
  let s : Fin 2 → TowerGenerator := ![i.slash g,i]
  let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 - MvPolynomial.X 1
  have eqn := fixed g (Subgroup.mem_top _)
  rw [modularSlash_value] at eqn
  have rel : MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun k ↦ (s k).value) P = 0 := by
    simpa [s,P] using sub_eq_zero.mpr eqn
  have germ := meromorphicOrderAt_eq_top_iff.mp ((TowerGenerator.relation_order_iff s P).mp rel z)
  change ∀ᶠ t : ℂ in 𝓝[≠] (z:ℂ), i.f (g • ofComplex t) = i.f (ofComplex t)
  simpa [s,P,TowerGenerator.slash_f,SL_slash_apply,Function.comp_def,sub_eq_zero] using germ

/-- The equation is pointwise even at nonanalytic values of the chosen
meromorphic representative, since the clearing factor vanishes there. -/
theorem fixed_rational_relation (i : TowerGenerator) (fixed : i.value ∈ slashFixed ⊤) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ ∀ z : ℍ, B.eval (analyticJ z)*i.f z = A.eval (analyticJ z) := by
  obtain ⟨⟨n,np,inv⟩,mer,cus⟩ := i.modular
  let _ : NeZero n := ⟨np.ne'⟩
  choose w wp cw using cus
  obtain ⟨B,nB,h⟩ := AnalyticPoles.cleared_weakForm inv mer wp cw
  let F (z : ℍ) := B.eval (analyticJ z)*i.f z
  have hol : MDiff F := h.1
  have invariance (g : SL(2,ℤ)) (z : ℍ) : F (g • z) = F z := by
    have germ : (fun t : ℂ ↦ F (g • ofComplex t)) =ᶠ[𝓝[≠] (z:ℂ)] F ∘ ofComplex := by
      filter_upwards [fixed_germ i fixed g z] with t eqn
      simpa only [F,comp_apply,analyticJ_invariant] using congrArg (B.eval (analyticJ (ofComplex t)) * ·) eqn
    have cont {f : ℍ → ℂ} (hf : MDiff f) : ContinuousAt (f ∘ ofComplex) (z:ℂ) :=
      ((UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt
    have sh : MDiff (fun t : ℍ ↦ F (g • t)) := hol.comp (mdifferentiable_smul (g := g)
      (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ); simp))
    simpa using tendsto_nhds_unique_of_eventuallyEq (cont sh).continuousWithinAt (cont hol).continuousWithinAt germ
  have per : Periodic (F ∘ ofComplex) 1 := OggCES.Compat.periodic_comp_ofComplex fun z ↦ by rw [← modular_T_smul, invariance]
  have cusp : MeromorphicInParameter (w 1) F := by simpa only [SlashAction.slash_one] using h.2.2 1
  obtain ⟨A,hA⟩ := levelOne_function_polynomial hol invariance
    (meromorphicAt_cuspFunction_one_of_nat_width (wp 1) hol per (WeakOrbit.cusp_meromorphic (wp 1) cusp))
  exact ⟨A,B,nB,hA⟩

/-- A full-level invariant representative satisfies a linear equation
with a nonvanishing denominator over the algebraic constants, at its own
Fourier width. -/
theorem fixed_arithmetic_fraction (i : TowerGenerator) (fixed : i.value ∈ slashFixed ⊤) :
    let w : ℕ := i.width
    let z := jAtWidth algebraicConstants w i.width.property
    let ext := LaurentEquation.change algebraicConstants.val.toRingHom
    ∃ a b : algebraicConstants[X], b.eval₂ HahnSeries.C z ≠ 0 ∧
      classicalLaurent i.fourier = ext (a.eval₂ HahnSeries.C z / b.eval₂ HahnSeries.C z) := by
  let w : ℕ := i.width
  have hw : 0 < w := i.width.property
  let z := jAtWidth algebraicConstants w hw
  let ext := LaurentEquation.change algebraicConstants.val.toRingHom
  obtain ⟨A,B,nB,r⟩ := fixed_rational_relation i fixed
  obtain ⟨Y,_,yv,ev⟩ := i.represents.evaluates
  have e := formal_of_pointwise (w := w) hw yv ev (C B * X - C A) (fun z ↦ by simp [r z])
  have ne : B.eval₂ HahnSeries.C (jAtWidth ℂ w hw) ≠ 0 := by
    intro van
    apply nB
    exact (transcendental_iff.mp (jAtWidth_transcendental ℂ hw)) B (by
      have al : algebraMap ℂ (LaurentSeries ℂ) = HahnSeries.C := RingHom.ext (LaurentSeries.algebraMap_apply ℂ)
      simpa only [aeval_def, al] using van)
  have alg := fieldAtWidth_arithmetic i.width.property (Subfield.subset_closure (s :=
    {x : Laurent | ∃ (f : ℍ → ℂ), IsCongruenceMeromorphicFunction f ∧ Represents i.width f x})
    ⟨i.f,i.modular,i.represents⟩)
  let s := classicalLaurent i.fourier
  let u : LaurentSeries algebraicConstants := {
    coeff := fun n ↦ ⟨s.coeff n,mem_algebraicClosure_iff.mpr (alg n)⟩
    isPWO_support' := s.isPWO_support.mono fun _ h e ↦ h (Subtype.ext e) }
  have su : ext u = s := by ext; rfl
  have zj : ext z = jAtWidth ℂ w hw := change_j _ _ _
  have l : B.eval₂ HahnSeries.C (ext z) * ext u = A.eval₂ HahnSeries.C (ext z) := by
    rw [zj,su]
    simpa! only [LaurentDescent.eval₂vars,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,coe_eval₂RingHom,sub_eq_zero,s,w] using e
  obtain ⟨a,b,nb,frac⟩ := LaurentEquation.descend_fraction z u A B (by change B.eval₂ HahnSeries.C (ext z) ≠ 0; rwa [zj]) l
  refine ⟨a,b,nb,?_⟩
  change s = ext _
  exact su.symm.trans (congrArg ext ((eq_div_iff nb).mpr ((mul_comm ..).trans frac)))

end OggCES.J0.CongruenceFourier
