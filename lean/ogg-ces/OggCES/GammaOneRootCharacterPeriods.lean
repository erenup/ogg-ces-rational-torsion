import OggCES.GammaOneTranslatedRootGerms
import OggCES.GammaOneConjugationDefects

/-! # Principal periods for the conjugation differences of the analytic root character -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open OggCES.J0 CongruenceFourier ModularForm CongruenceSubgroup UpperHalfPlane Filter Set Function
open scoped MatrixGroups Topology

/-- The single congruence period of a representative of the d-slash quotient
kills the d-conjugation difference of the analytic root character. -/
theorem root_character_has_period {n p : ℕ} (pos : 0<n) (i j : TowerGenerator) (d : SL(2,ℤ))
    (nz : i.value≠0) (radical : j.value^n=modularSlash d i.value/i.value)
    (R : ℂ → ℂ) (normal : MeromorphicNFOn R {z | 0 < z.im})
    (power : ∀ z : ℍ, R^n =ᶠ[𝓝[≠] (z:ℂ)] i.f ∘ ofComplex)
    (ex : ∃ w : ℍ, R w ≠ 0) (χ : Gamma p →* rootsOfUnity n ℂ)
    (law : ∀ k : Gamma p, ∀ z : ℍ, R ((k.val • z : ℍ):ℂ) = ((χ k).val : ℂ)*R z) :
    ∃ t>0, ∀ k : Gamma p, k.val ∈ Gamma t → conjugationDifference χ d k = 1 := by
  obtain ⟨c,_,germs⟩ := translated_root_germs pos i j d nz radical R normal power
  obtain ⟨t,ht,fix⟩ := j.modular.1
  obtain ⟨v,hv⟩ := ex
  let w := d⁻¹ • v
  refine ⟨t,ht,fun k hk ↦ ?_⟩
  let l : Gamma p := ⟨d*k.val*d⁻¹,(Gamma_normal p).conj_mem _ k.property d⟩
  have invariant (z : ℍ) : j.f (k.val • z) = j.f z := by
    simpa only [SL_slash_apply, neg_zero, zpow_zero, mul_one] using congrFun (fix k.val hk) z
  have leftLaw (u : ℍ) : R ((d • (k.val • u) : ℍ):ℂ) = ((χ l).val : ℂ)*R ((d • u : ℍ):ℂ) := by
    have e := law l (d • u)
    change R (((d*k.val*d⁻¹) • (d • u) : ℍ):ℂ) = _ at e
    simpa only [mul_smul,inv_smul_smul] using e
  have scalar : ∀ᶠ a in 𝓝[≠] (w:ℂ),
      ((χ l).val : ℂ)*R (meromorphicRootMobius d a) = ((χ k).val : ℂ)*R (meromorphicRootMobius d a) := by
    have inside : ∀ᶠ a in 𝓝[≠] (w:ℂ), 0<a.im := mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)
    filter_upwards [germs w,(meromorphicRootMobius_punctured k.val w).eventually (germs (k.val • w)),inside]
      with a atW atK ha
    let u : ℍ := ⟨a,ha⟩
    have atD : R ((d • u : ℍ):ℂ) = c*(j.f u*R u) := by
      simpa only [meromorphicRootMobius,comp_apply,ofComplex_apply_of_im_pos ha,u] using atW
    have eqn : R ((d • (k.val • u) : ℍ):ℂ) = c*(j.f (k.val • u)*R ((k.val • u : ℍ):ℂ)) := by
      simpa only [meromorphicRootMobius,comp_apply,ofComplex_apply_of_im_pos ha,ofComplex_apply] using atK
    rw [leftLaw,invariant,law] at eqn
    have act : meromorphicRootMobius d a = ((d • u : ℍ):ℂ) := by
      simp only [meromorphicRootMobius,ofComplex_apply_of_im_pos ha,u]
    rw [act,eqn,atD]
    ring
  have same : ((χ l).val : ℂ) = ((χ k).val : ℂ) := by
    by_contra different
    have zero : R ∘ meromorphicRootMobius d =ᶠ[𝓝[≠] (w:ℂ)] (0 : ℂ → ℂ) := by
      filter_upwards [scalar] with a h
      by_contra ne
      exact different (mul_right_cancel₀ ne h)
    have posD : 0 < (meromorphicRootMobius d (w:ℂ)).im := (d • ofComplex (w:ℂ) : ℍ).im_pos
    have nf := (normal posD).comp_analyticAt (meromorphicRootMobius_analytic d w)
    have nf0 : MeromorphicNFAt (0 : ℂ → ℂ) (w:ℂ) := analyticAt_const.meromorphicNFAt
    have van := ((nf.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds nf0).mp zero).eq_of_nhds
    apply hv
    simpa only [comp_apply,meromorphicRootMobius,ofComplex_apply,w,smul_inv_smul,Pi.zero_apply] using van
  have e : χ l=χ k := Subtype.ext (Units.ext same)
  change χ l/χ k=1
  rw [e,div_self']

end OggCES.J1.PrincipalCharacter

