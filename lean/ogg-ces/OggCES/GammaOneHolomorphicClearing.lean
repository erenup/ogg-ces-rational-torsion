import OggCES.GammaOneNormalizedCusp
import OggCES.GammaOneTateAlgebraicSupport
import OggCES.TowerAlgebraicPoleClearing

/-! # Clearing the complex interior poles of the actual X₁ radicals -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open PadicDisc Filter Function UpperHalfPlane
open scoped Topology Manifold MatrixGroups Polynomial

/-- At a complex zero or pole of an arithmetic X₁ function, the value of j is algebraic. -/
theorem algebraic_complex_j_at_divisor (N : ℕ) [NeZero N] (f : x1FunctionField N) (hf : f ≠ 0)
    (z : ℍ) (support : towerValuation z (towerEmbedding N f).val ≠ 1) : IsAlgebraic ℤ (analyticJ z) := by
  let ρ := (interiorGerm z).comp ((slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N))
  have hol : AnalyticAt ℂ (analyticJ ∘ ofComplex) (z:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp analyticJ_holomorphic).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have coord : (ρ (rationalCoordinate N)).val = ((analyticJ ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
    change (interiorGerm z (towerEmbedding N (rationalCoordinate N)).val).val = _
    rw [towerEmbedding_rationalCoordinate,interiorGerm_generator]
    apply Germ.coe_eq.mpr
    filter_upwards with q
    change analyticJ (dilatePoint 1 one_pos (ofComplex q)) = analyticJ (ofComplex q)
    apply congrArg analyticJ
    ext
    simp [dilatePoint]
  simpa only [comp_apply,ofComplex_apply] using algebraic_j_at_realization N ρ _ hol coord f hf support

/-- There is one initial integral clearing polynomial for the ordinary and translated
radical. Each nonzero multiple makes their indicated products holomorphic on the
upper half-plane, using the normalized complex representatives at every interior point. -/
theorem holomorphic_root_clearings (N n : ℕ) [NeZero N] (hn : 0 < n) {r : ℕ} (hr : 0 < r)
    (f : (x1FunctionField N)ˣ) {G : PowerSeries ℚ} (M : CuspModel (towerEmbedding N f.val).val G)
    (R : CuspRoot n ((towerRepresentative (towerEmbedding N f.val).val).f ∘ ofComplex))
    (T : CuspRoot n ((towerRepresentative (rationalShift hr (towerEmbedding N f.val).val /
      (towerEmbedding N f.val).val)).f ∘ ofComplex)) :
    ∃ A : ℤ[X], A ≠ 0 ∧ ∀ P : ℤ[X], P ≠ 0 → A ∣ P →
      let D := PoleClearing.clearingForm P ∘ ofComplex
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ, H =ᶠ[𝓝[≠] (z:ℂ)] D*R.root) ∧
      (∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H {z | 0 < z.im} ∧ ∀ z : ℍ,
        H =ᶠ[𝓝[≠] (z:ℂ)] (D * fun v : ℂ ↦ D (v+(r:ℂ)⁻¹))*T.root) := by
  let a := (towerEmbedding N f.val).val
  have nz : a ≠ 0 := (map_ne_zero ((slashFixed (Gamma1 N)).subtype.comp (towerEmbedding N))).mpr f.ne_zero
  have alg (z : ℍ) (supp : towerValuation z M.generator.value ≠ 1) : IsAlgebraic ℤ (analyticJ z) :=
    algebraic_complex_j_at_divisor N f.val f.ne_zero z (M.value ▸ supp)
  have nonzero : M.generator.value ≠ 0 := M.value.symm ▸ nz
  obtain ⟨A,an,bounds⟩ := M.generator.clearing_orders nonzero alg
  let F := M.generator.f ∘ ofComplex
  have mer : MeromorphicOn F {z | 0 < z.im} := fun z hz ↦ M.generator.modular.2.1 ⟨z,hz⟩
  have ord (z : ℍ) := (R.power z).trans (M.interior_agree z)
  have tr (z : ℍ) : T.root^n =ᶠ[𝓝[≠] (z:ℂ)] LargePrime.quotientOfTranslate r F := by
    apply ((T.power z).trans (M.translation_agree hr nz z)).trans
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with t ht
    have hs : 0 < (t+(r:ℂ)⁻¹).im := by simpa [Complex.add_im,Complex.inv_im] using ht
    change M.generator.f ((r:ℝ)⁻¹ +ᵥ ofComplex t) / M.generator.f (ofComplex t) =
      M.generator.f (ofComplex (t+(r:ℂ)⁻¹)) / M.generator.f (ofComplex t)
    congr 2
    apply UpperHalfPlane.ext
    simp [coe_vadd,ofComplex_apply_of_im_pos ht,ofComplex_apply_of_im_pos hs,add_comm]
  exact ⟨A,an,ComplexFourier.holomorphic_root_clearings_of_orders F mer A bounds hn R.root T.root
    R.normal.meromorphicOn T.normal.meromorphicOn ord tr⟩

end OggCES.J1.Cuspidal

