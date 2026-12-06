module

public import OggCES.ModularEquationDegree

/-! Complex points of the actual modular equation in the finite j-chart. -/

@[expose] public section
noncomputable section
namespace OggCES.J0

open Function Filter Polynomial UpperHalfPlane ModularForm
open scoped Polynomial Topology MatrixGroups Manifold
attribute [local instance] PlaneNormalization.polynomialOnPlane

/-- Every finite complex value occurs as the j-invariant of a point of the
upper half-plane. Otherwise the reciprocal of j-a would be a polynomial in j. -/
theorem analyticJ_surjective : Surjective analyticJ := by
  intro a
  by_contra! missing
  let f := fun z : ℍ ↦ (analyticJ z-a)⁻¹
  have nz (z : ℍ) : analyticJ z-a ≠ 0 := sub_ne_zero.mpr (missing z)
  have hol : MDiff f := (analyticJ_holomorphic.sub mdifferentiable_const).inv nz
  have inv (g : SL(2,ℤ)) (z : ℍ) : f (g • z) = f z := by simp only [f,analyticJ_invariant]
  have merJ : MeromorphicAt (cuspFunction 1 analyticJ) 0 :=
    (MeromorphicAt.meromorphicAt_congr analyticJ_cusp_eq).mpr (analyticJUnit_analytic.meromorphicAt.div analyticAt_id.meromorphicAt)
  have mer : MeromorphicAt (cuspFunction 1 f) 0 := by
    apply (MeromorphicAt.meromorphicAt_congr (g := fun q ↦ (cuspFunction 1 analyticJ q-a)⁻¹) ?_).mpr
      ((merJ.sub (MeromorphicAt.const a (0:ℂ))).inv)
    filter_upwards [self_mem_nhdsWithin] with q nq
    simp only [cuspFunction,Periodic.cuspFunction_eq_of_ne_zero 1 _ (show q ≠ 0 from nq),comp_apply,f]
  obtain ⟨P,eqn⟩ := levelOne_function_polynomial hol inv mer
  let Q := P*(X-C a)-1
  have zQ : Q = 0 := by
    by_contra h
    obtain ⟨z,hz⟩ := exists_polynomial_analyticJ_ne_zero h
    exact hz (by simp [Q,← eqn z,f,nz])
  have absurd := congrArg (Polynomial.eval a) zQ
  simp [Q] at absurd

/-- The image of z ↦ (j(z),j(Nz)) contains every affine complex point of its
minimal modular equation, including the fibers with repeated roots. -/
theorem modular_plane_point_iff {N : ℕ} [NeZero N] (hn : 0 < N) (a b : ℂ) :
    ((minpoly ℂ[X] (PlaneNormalization.second ℂ N hn.ne')).map (evalRingHom a)).IsRoot b ↔
      ∃ z : ℍ, analyticJ z = a ∧ analyticJ (dilatePoint N hn z) = b := by
  classical
  let _ : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex
  obtain ⟨z,rfl⟩ := analyticJ_surjective a
  constructor
  · intro h
    rw [ModularEquation.complex_minpoly_orbit hn z] at h
    change (∏ i : GammaZeroCosets N, (X-C (analyticJBranch hn i z))).eval b = 0 at h
    rw [Polynomial.eval_prod] at h
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i.out⁻¹ • z,analyticJ_invariant _ _,?_⟩
    exact (sub_eq_zero.mp (by simpa using hi : b - analyticJBranch hn i z = 0)).symm
  · rintro ⟨v,hj,rfl⟩
    rw [← hj,ModularEquation.complex_minpoly_orbit hn v]
    change (∏ i : GammaZeroCosets N, (X - C (analyticJBranch hn i v))).eval _ = 0
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : GammaZeroCosets N))
    simp [analyticJBranch_mk]

end OggCES.J0
