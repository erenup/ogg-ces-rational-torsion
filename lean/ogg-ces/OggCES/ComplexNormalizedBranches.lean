import OggCES.ComplexNormalizedPoint
import OggCES.HeckeGermBranches
import OggCES.MeromorphicModularity

/-! The embeddings at a fixed complex point keep the distinct analytic
branches, even when their residues coincide. -/

section
noncomputable section
namespace OggCES.J0.ComplexNormalizedPoint
open Function Filter UpperHalfPlane Polynomial PlaneNormalization ComplexFourier
open GlobalTate FourierBaseChange DiscCenter HeckeBranches
open scoped MatrixGroups Polynomial Topology
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  PlaneNormalization.polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N) (z : ℍ)
local notation "K" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'
local notation "Reg" => regular ℂ N hn.ne'

def pullGerm (g : SL(2,ℤ)) : germs ((g • z:ℍ):ℂ) →+* germs (z:ℂ) where
  toFun x := ⟨x.val.compTendsto _ (meromorphicRootMobius_punctured g z),by
    obtain ⟨F,m,eq⟩ := x.property
    rw [← eq]
    refine ⟨F ∘ meromorphicRootMobius g,?_,rfl⟩
    apply MeromorphicAt.comp_analyticAt _ (meromorphicRootMobius_analytic g z)
    simpa only [meromorphicRootMobius,ofComplex_apply] using m⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := by rintro ⟨_,F,_,rfl⟩ ⟨_,G,_,rfl⟩; rfl
  map_add' := by rintro ⟨_,F,_,rfl⟩ ⟨_,G,_,rfl⟩; rfl

theorem transformed_realization (g : SL(2,ℤ)) :
    (pullGerm z g).comp (realization hn (g • z)) = complex hn z g := by
  let := plane_fractionField ℂ N hn.ne'
  apply IsFractionRing.ringHom_ext (A := B)
  intro a
  change pullGerm z g (realization hn (g • z) (algebraMap B K a)) = complex hn z g (algebraMap B K a)
  rw [realization_regular,complex_regular]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w ↦ congrArg (planeFunction hn a) (ofComplex_apply _)

theorem transformed_limit (g : SL(2,ℤ)) (x : Reg) :
    (complex hn z g x.val).val.Tendsto (𝓝 (evaluation hn (g • z) x)) := by
  rw [← transformed_realization]
  have lim : (realization hn (g • z) x.val).val.Tendsto (𝓝 (evaluation hn (g • z) x)) :=
    residueValue_spec _ _
  change (pullGerm z g (realization hn (g • z) x.val)).val.Tendsto _
  generalize realization hn (g • z) x.val = t at lim ⊢
  obtain ⟨_,F,_,rfl⟩ := t
  exact (Germ.coe_tendsto.mp lim).comp (meromorphicRootMobius_punctured g z)

def orbitGerm (i : GammaZeroCosets N) : K →+* germs (z:ℂ) := complex hn z i.out⁻¹

private theorem second_branch (i : GammaZeroCosets N) :
    (orbitGerm hn z i (algebraMap B K (polynomial hn X))).val =
      ((analyticJBranch hn i ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  unfold orbitGerm
  rw [complex_regular]
  change ((fun w : ℂ ↦ planeFunction hn (polynomial hn X) (i.out⁻¹ • ofComplex w)) : Germ (𝓝[≠] (z:ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  apply Germ.coe_eq.mpr
  filter_upwards with w
  change ((X : ℂ[X][X]).map _).eval _ = _
  simp [analyticJBranch]

theorem orbitGerm_injective : Injective (orbitGerm hn z) := by
  intro i k h
  have e := congrArg Subtype.val (RingHom.congr_fun h (algebraMap B K (polynomial hn X)))
  rw [second_branch,second_branch] at e
  exact analyticJBranch_injective hn (analytic_unique z (branchInRing hn i).property.1
    (branchInRing hn k).property.1 (Germ.coe_eq.mp e))

def baseGerm : RatFunc ℂ →+* germs (z:ℂ) := (realization hn z).comp (algebraMap (RatFunc ℂ) K)

theorem fixed_base (i : GammaZeroCosets N) :
    (orbitGerm hn z i).comp (algebraMap (RatFunc ℂ) K) = baseGerm hn z := by
  apply IsFractionRing.ringHom_ext (A := ℂ[X])
  intro P
  have co : algebraMap ℂ[X] K P = algebraMap B K (polynomial hn (C P)) := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] B K]
    congr 1
    simp only [polynomial,coe_eval₂RingHom,eval₂_C]
    rfl
  change orbitGerm hn z i (algebraMap (RatFunc ℂ) K (algebraMap ℂ[X] (RatFunc ℂ) P)) = realization hn z _
  rw [← IsScalarTower.algebraMap_apply,co]
  unfold orbitGerm
  rw [complex_regular,realization_regular]
  apply Subtype.ext
  change ((fun w : ℂ ↦ planeFunction hn (polynomial hn (C P)) (i.out⁻¹ • ofComplex w)) : Germ (𝓝[≠] (z:ℂ)) ℂ) =
    (planeFunction hn (polynomial hn (C P)) ∘ ofComplex : ℂ → ℂ)
  rw [planeFunction_polynomial]
  apply Germ.coe_eq.mpr
  filter_upwards with w
  change ((C P : ℂ[X][X]).map _).eval _ = ((C P : ℂ[X][X]).map _).eval _
  simp only [Polynomial.map_C,eval_C,coe_evalRingHom]
  exact congrArg (fun t ↦ P.eval t) (analyticJ_invariant i.out⁻¹ (ofComplex w))

end OggCES.J0.ComplexNormalizedPoint
