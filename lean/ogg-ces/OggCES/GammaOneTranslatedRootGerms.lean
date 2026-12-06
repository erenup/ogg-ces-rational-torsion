import OggCES.GammaOneMeromorphicRoots
import OggCES.TowerAnalyticSquareCharacter

/-! # Identifying the conjugate quotient of a meromorphic root on the upper half-plane -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open OggCES.J0 CongruenceFourier UpperHalfPlane ModularForm Complex Filter Set Function
open scoped MatrixGroups Topology

/-- A congruence radical for a slash quotient represents the quotient of
the actual meromorphic roots up to one constant nth root of unity,
simultaneously at every point of the upper half-plane. -/
theorem translated_root_germs {n : ℕ} (pos : 0<n) (i j : TowerGenerator) (d : SL(2,ℤ))
    (nz : i.value≠0) (radical : j.value^n = modularSlash d i.value / i.value)
    (R : ℂ → ℂ) (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] i.f ∘ ofComplex) :
    ∃ c : ℂ, c^n=1 ∧ ∀ z : ℍ,
      R ∘ meromorphicRootMobius d =ᶠ[𝓝[≠] (z:ℂ)] fun q ↦ c*(j.f (ofComplex q)*R q) := by
  let U := {q : ℂ | 0<q.im}
  let H := R ∘ meromorphicRootMobius d
  let B := (j.f ∘ ofComplex)*R
  have mb : MeromorphicOn B U := fun q hq ↦
    (j.modular.2.1 (⟨q,hq⟩ : ℍ)).mul (normal hq).meromorphicAt
  have nh : MeromorphicNFOn H U := by
    intro q hq
    let w : ℍ := ⟨q,hq⟩
    have hd : 0 < (meromorphicRootMobius d q).im := (d • ofComplex q : ℍ).im_pos
    exact (normal hd).comp_analyticAt (meromorphicRootMobius_analytic d w)
  have localPower (z : ℍ) : H^n =ᶠ[𝓝[≠] (z:ℂ)] B^n := by
    have e := congrArg (interiorGerm z) ((eq_div_iff nz).mp radical)
    rw [map_mul,map_pow,modularSlash_value,interiorGerm_generator,interiorGerm_generator,interiorGerm_generator] at e
    have germs := Germ.coe_eq.mp (congrArg Subtype.val e)
    filter_upwards [germs,(meromorphicRootMobius_punctured d z).eventually (power (d • z)),power z]
      with q eqn hq base
    change (j.f (ofComplex q))^n * i.f (ofComplex q) = (i.slash d).f (ofComplex q) at eqn
    change R (meromorphicRootMobius d q)^n = i.f (ofComplex (meromorphicRootMobius d q)) at hq
    change R q^n = i.f (ofComplex q) at base
    change R (meromorphicRootMobius d q)^n = (j.f (ofComplex q)*R q)^n
    rw [hq,mul_pow,base,eqn]
    simp [meromorphicRootMobius,TowerGenerator.slash_f,SL_slash_apply]
  have same : H^n =ᶠ[codiscreteWithin U] B^n := by
    rw [EventuallyEq,Filter.Eventually,mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro q hq
    filter_upwards [localPower ⟨q,hq⟩] with r eqn
    exact Or.inl eqn
  have matchPower := same.trans ((toMeromorphicNFOn_eqOn_codiscrete mb).pow_const n)
  obtain ⟨c,cn,law⟩ := meromorphic_roots_eq_up_to_scalar isOpen_upperHalfPlaneSet
    ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I,by simp⟩) nh
    (meromorphicNFOn_toMeromorphicNFOn B U) pos matchPower
  refine ⟨c,cn,fun z ↦ ?_⟩
  have inside : ∀ᶠ q in 𝓝[≠] (z:ℂ), q∈U :=
    mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  filter_upwards [mb.toMeromorphicNFOn_eq_self_on_nhdsNE z.im_pos,inside] with q eqn hq
  exact (law hq).trans (congrArg (c*·) eqn)

end OggCES.J1.PrincipalCharacter

