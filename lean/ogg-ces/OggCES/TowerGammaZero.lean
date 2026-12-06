import OggCES.PrincipalFixedTower
import OggCES.PlaneFractionModularity

/-! The actual Fourier elements of the rational plane field inside the
arithmetic tower, and the modular stabilizer of the level generator. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier

open Function Filter UpperHalfPlane ComplexFourier TraceCongruence ModularForm
open CongruenceSubgroup PowerSeries
open scoped MatrixGroups Topology Manifold

def dilatedJGenerator (d : ℕ) (hd : 0 < d) : TowerGenerator where
  width := 1
  f z := analyticJ (dilatePoint d hd z)
  fourier := IntegralFourier.specialize ℂ (IntegralFourier.substitute d hd.ne' IntegralFourier.j)
  modular := by
    refine ⟨⟨d, hd, fun g hg ↦ ?_⟩, fun z ↦ ?_, fun g ↦ ?_⟩
    · ext z
      simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one] using
        analyticJ_dilate_invariant hd (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1) z
    · exact ((UpperHalfPlane.mdifferentiable_iff.mp
        (analyticJ_holomorphic.comp (dilate_mdifferentiable d hd))).analyticAt
          (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).meromorphicAt
    · simpa [SL_slash_def, evaluateOnGammaZero] using
        (plane_at_cusps hd (Polynomial.X : Polynomial (Polynomial ℂ)) g)
  represents := by
    let U := fun q : ℂ ↦ analyticJUnit (q^d)
    let Y := fun q : ℂ ↦ U q / q^d
    refine ⟨Y, U, -(d:ℤ), 1, fun z ↦ ?_, ?_, by simp [U, zero_pow hd.ne'], ?_, fun i ↦ ?_, ?_⟩
    · have qz : Periodic.qParam 1 (dilatePoint d hd z) = (Periodic.qParam 1 z)^d := by
        simp only [Periodic.qParam,dilatePoint,Complex.ofReal_one,div_one,← Complex.exp_nat_mul]
        congr 1
        ring
      simp only [show ((1 : ℕ+) : ℕ) = 1 from rfl, Nat.cast_one]
      rw [analyticJ_eq_unit_div_q, qz]
    · have a : AnalyticAt ℂ analyticJUnit ((0:ℂ)^d) := by simpa [zero_pow hd.ne'] using analyticJUnit_analytic
      exact a.comp (f := fun q : ℂ ↦ q^d) (analyticAt_id.pow d)
    · exact Eventually.of_forall fun q ↦ by simp [Y, div_eq_mul_inv, mul_comm]
    · simp only [U, JFourier.taylor_dilatedJUnit d hd.ne', coeff_map, one_mul, Int.coe_castRingHom]
      exact (isIntegral_intCast _).isAlgebraic
    · rw [JFourier.dilated_fraction, map_div₀, IntegralFourier.specialize_series,
        IntegralFourier.specialize_series]
      simp [laurent, U, JFourier.taylor_dilatedJUnit d hd.ne', div_eq_mul_inv, mul_comm]

theorem dilatedJ_fixed_iff {d : ℕ} (hd : 0 < d) (g : SL(2,ℤ)) :
    modularSlash g (dilatedJGenerator d hd).value = (dilatedJGenerator d hd).value ↔ g ∈ Gamma0 d := by
  let i := dilatedJGenerator d hd
  rw [modularSlash_value]
  constructor
  · intro e
    have H : ∀ z : ℍ, i.f (g • z) = i.f z := by
      let s : Fin 2 → TowerGenerator := ![i.slash g, i]
      let P : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 - MvPolynomial.X 1
      have rel : MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun k ↦ (s k).value) P = 0 := by
        simpa [s, P] using sub_eq_zero.mpr e
      have van := (TowerGenerator.relation_order_iff s P).mp rel
      intro z
      have ev := meromorphicOrderAt_eq_top_iff.mp (van z)
      have germ : (fun t : ℂ ↦ i.f (g • ofComplex t) - i.f (ofComplex t)) =ᶠ[𝓝[≠] (z:ℂ)] 0 := by
        change ∀ᶠ t : ℂ in 𝓝[≠] (z:ℂ), i.f (g • ofComplex t) - i.f (ofComplex t) = 0
        simpa [s, P, TowerGenerator.slash_f, SL_slash_apply, Function.comp_def] using ev
      have hol : MDiff i.f := analyticJ_holomorphic.comp (dilate_mdifferentiable d hd)
      have shifted : MDiff (fun v : ℍ ↦ i.f (g • v)) := hol.comp
        (mdifferentiable_smul (g := g) (by change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ g).det : ℝ); simp))
      have cont {F : ℍ → ℂ} (h : MDiff F) : ContinuousAt (F ∘ ofComplex) (z:ℂ) :=
        ((UpperHalfPlane.mdifferentiable_iff.mp h).analyticAt
          (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).continuousAt
      have atz := tendsto_nhds_unique_of_eventuallyEq ((cont shifted).sub (cont hol)).continuousWithinAt
        (tendsto_const_nhds (x := (0:ℂ))) germ
      simpa using sub_eq_zero.mp atz
    exact (analyticJ_pair_stabilizer d hd g).mp (fun z ↦ Prod.ext (analyticJ_invariant _ _) (H z))
  · intro hg
    apply TowerGenerator.value_eq_of_function_eq
    ext z
    simpa [TowerGenerator.slash_f, SL_slash_apply, dilatedJGenerator] using analyticJ_dilate_invariant hd hg z

/-- The given rational modular field embeds in the actual Γ₀(N)-fixed field. -/
def rationalFixedEmbedding (N : ℕ) : IntegralFourier.jField N →+* slashFixed (Gamma0 N) := by
  let E := (embedAt (w := 1) one_pos).comp (IntegralFourier.specialize ℂ)
  let F := (slashFixed (Gamma0 N)).map tower.subtype
  have sub : IntegralFourier.jField N ≤ F.comap E := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨d, hd, div, rfl⟩
    let i := dilatedJGenerator d (Nat.pos_of_ne_zero hd)
    refine ⟨i.value, fun g hg ↦ (dilatedJ_fixed_iff (Nat.pos_of_ne_zero hd) g).mpr ?_, rfl⟩
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
    exact (Int.natCast_dvd_natCast.mpr div).trans hg
  let liftH : IntegralFourier.jField N →+* tower :=
    (E.comp (IntegralFourier.jField N).subtype).codRestrict tower fun x ↦ by
      obtain ⟨v, _, eq⟩ := sub x.property
      exact eq ▸ v.property
  exact liftH.codRestrict _ fun x ↦ by
    obtain ⟨v, hv, eq⟩ := sub x.property
    have e : v = liftH x := Subtype.ext eq
    exact e ▸ hv

end OggCES.J0.CongruenceFourier
