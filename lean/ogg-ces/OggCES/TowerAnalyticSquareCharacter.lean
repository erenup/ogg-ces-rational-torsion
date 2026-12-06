import OggCES.DyadicEllipticMultiplier
import OggCES.TowerAnalyticRepresentatives
import OggCES.MeromorphicModularity

/-! # Transporting an analytic square-root character to the arithmetic tower -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier UpperHalfPlane ModularForm Set Filter Function
open scoped MatrixGroups Manifold Topology

/-- A tower generator whose square is represented by the square of a
holomorphic function differs from that analytic root by one global sign
on punctured neighborhoods throughout the upper half-plane. -/
theorem analytic_root_germs (i j : TowerGenerator) {H : ℍ → ℂ} (hol : MDiff H)
    (square : i.value ^ 2 = j.value) (shape : j.f = fun w ↦ H w ^ 2) :
    ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ z : ℍ, (i.f ∘ ofComplex) =ᶠ[𝓝[≠] (z : ℂ)] fun q ↦ c * H (ofComplex q) := by
  let U := {q : ℂ | 0 < q.im}
  let F := i.f ∘ ofComplex
  let R := H ∘ ofComplex
  have mf : MeromorphicOn F U := fun q hq ↦ i.modular.2.1 ⟨q, hq⟩
  have hr : MeromorphicNFOn R U := fun _ hq ↦
    ((UpperHalfPlane.mdifferentiable_iff.mp hol).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hq)).meromorphicNFAt
  have germs (z : ℍ) : F ^ 2 =ᶠ[𝓝[≠] (z : ℂ)] R ^ 2 := by
    have eqn := congrArg (interiorGerm z) square
    rw [map_pow, interiorGerm_generator, interiorGerm_generator] at eqn
    have e := Germ.coe_eq.mp (congrArg Subtype.val eqn)
    filter_upwards [e] with q eqn
    change i.f (ofComplex q) ^ 2 = j.f (ofComplex q) at eqn
    change i.f (ofComplex q) ^ 2 = H (ofComplex q) ^ 2
    simpa only [shape] using eqn
  have codisc : F ^ 2 =ᶠ[codiscreteWithin U] R ^ 2 := by
    rw [EventuallyEq, Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro q hq
    filter_upwards [germs ⟨q, hq⟩] with r eqn
    left
    exact eqn
  have same := ((toMeromorphicNFOn_eqOn_codiscrete mf).symm.pow_const 2).trans codisc
  obtain ⟨c, hc, eqn⟩ := meromorphic_roots_eq_up_to_scalar isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩)
    (meromorphicNFOn_toMeromorphicNFOn F U) hr (by decide : 0 < 2) same
  refine ⟨c, hc, fun z ↦ ?_⟩
  have inside : ∀ᶠ q in 𝓝[≠] (z : ℂ), q ∈ U :=
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  filter_upwards [(mf.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos).symm, inside] with q normal hq
  exact normal.trans (eqn hq)

/-- An integral scalar in the transformation law of the holomorphic root
acts by that same scalar on its square root in the full Fourier tower. -/
theorem modularSlash_of_analytic_square (i j : TowerGenerator) {H : ℍ → ℂ} (hol : MDiff H)
    (square : i.value ^ 2 = j.value) (shape : j.f = fun w ↦ H w ^ 2) (g : SL(2, ℤ)) (s : ℤ)
    (law : ∀ w : ℍ, H (g • w) = (s : ℂ) * H w) :
    modularSlash g i.value = (s : tower) * i.value := by
  obtain ⟨c, _, localEq⟩ := analytic_root_germs i j hol square shape
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  rw [modularSlash_value, map_mul, map_intCast, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(meromorphicRootMobius_punctured g z).eventually (localEq (g • z)), localEq z] with q atG atQ
  have eqn : i.f (g • ofComplex q) = c * H (g • ofComplex q) := by
    simpa only [Function.comp_def, meromorphicRootMobius, ofComplex_apply] using atG
  change ((i.slash g).f ∘ ofComplex) q = (s : ℂ) * i.f (ofComplex q)
  simp only [Function.comp_def, TowerGenerator.slash_f, SL_slash_apply, neg_zero, zpow_zero, mul_one]
  rw [eqn, law, show i.f (ofComplex q) = c * H (ofComplex q) from atQ]
  ring

end OggCES.J0.DyadicCharacter

