module

public import OggCES.JFiniteExtension

/-! The Fricke substitution interchanges the two j-functions, so that either
coordinate of the plane modular curve is integral over the other. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.JFourier

open Filter Function Polynomial UpperHalfPlane LaurentDescent
open scoped MatrixGroups Topology Polynomial

theorem dilate_inversion {N : ℕ} (hn : 0 < N) (z : ℍ) :
    dilatePoint N hn (ModularGroup.S • dilatePoint N hn z) = ModularGroup.S • z := by
  apply UpperHalfPlane.ext
  simp only [UpperHalfPlane.modular_S_smul,dilatePoint]
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [neg_mul_eq_neg_mul, mul_inv_rev]
  field_simp

/-- The two Fourier coordinates also satisfy a monic equation with their
roles interchanged, as an identity over the rational Laurent field. -/
theorem reverse_modular_equation (N : ℕ) (hN : N ≠ 0) :
    ∃ Q : ℚ[X][X], Q.Monic ∧ eval₂vars (jSeriesN N hN) jSeries Q = 0 := by
  classical
  let : NeZero N := ⟨hN⟩
  let : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex
  let pos := Nat.pos_of_ne_zero hN
  obtain ⟨P,hm,hP⟩ := exists_analyticModularPolynomial N
  have vanish (z : ℍ) : evaluateOnGammaZero pos P z = 0 := by
    change Polynomial.eval (analyticJ (dilatePoint N pos z)) _ = 0
    rw [hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : SL(2,ℤ)) : GammaZeroCosets N))
    simp [analyticJBranch_mk]
  have swap (z : ℍ) :
      (P.map (Polynomial.evalRingHom (analyticJ (dilatePoint N pos z)))).eval (analyticJ z) = 0 := by
    simpa only [evaluateOnGammaZero,analyticJ_invariant,dilate_inversion] using
      vanish (ModularGroup.S • dilatePoint N pos z)
  have eqn : eval₂vars (complexify (jSeriesN N hN)) (complexify jSeries) P = 0 := by
    rw [show complexify (jSeriesN N hN) = _ from complexify_asLaurent _,
      show complexify jSeries = _ from complexify_asLaurent _]
    apply LaurentEvaluation.eq_zero_of_zero_germ
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q nq hq
    have nonzero : q ≠ 0 := nq
    have posIm := Periodic.im_invQParam_pos_of_norm_lt_one (h := 1) one_pos (mem_ball_zero_iff.mp hq) nonzero
    let z := ofComplex (Periodic.invQParam 1 q)
    have eq : Periodic.qParam 1 z = q := by
      simpa [z,ofComplex_apply_of_im_pos posIm] using Periodic.qParam_right_inv one_ne_zero nonzero
    have hj := hasSum_laurentSeries 1 one_pos z
    have one : dilatePoint 1 one_pos z = z := by ext; simp [dilatePoint]
    rw [IntegralFourier.substitute_one,one] at hj
    simpa only [eq,swap] using LaurentEvaluation.eval₂vars (Periodic.qParam_ne_zero _)
      (hasSum_laurentSeries N pos z) hj P
  obtain ⟨Q,hQ,_,rel⟩ := monic_relation_descent _ _ P hm eqn
  exact ⟨Q,hQ,rel⟩

end OggCES.J0.JFourier
