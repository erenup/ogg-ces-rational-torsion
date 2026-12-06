import OggCES.ComplexCuspBranches
import OggCES.ReciprocalNormDegree

/-! The distinct complex cusp-germ embeddings above the reciprocal rational parameter. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter UpperHalfPlane Polynomial ComplexFourier GlobalTate FourierBaseChange
open DiscCenter PlaneNormalization NormalizedCharts
open scoped MatrixGroups Polynomial Topology
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "K" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'

def orbit (i : GammaZeroCosets N) := branch hn i.out⁻¹

theorem polynomial_germ (g : SL(2,ℤ)) (P : ℂ[X][X]) :
    (branch hn g (algebraMap B K (polynomial hn P))).val =
      ((fun q : ℂ ↦ evaluateOnGammaZero hn P (g • parameterPoint N q)) : Germ (𝓝[≠] (0:ℂ)) ℂ) := by
  rw [branch_plane]
  change ((fun q : ℂ ↦ planeFunction hn (polynomial hn P) (g • parameterPoint N q)) : Germ (𝓝[≠] (0:ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  rfl

theorem orbit_injective : Injective (orbit hn) := by
  intro i k eqn
  let b := polynomial hn X
  have e := congrArg Subtype.val (RingHom.congr_fun eqn (algebraMap B K b))
  unfold orbit at e
  dsimp only [b] at e
  rw [polynomial_germ,polynomial_germ] at e
  have same : analyticJBranch hn i ∘ parameterPoint N =ᶠ[𝓝[≠] (0:ℂ)] analyticJBranch hn k ∘ parameterPoint N := by
    filter_upwards [Germ.coe_eq.mp e] with q h
    simpa only [evaluateOnGammaZero,Polynomial.map_X,eval_X,comp_apply,analyticJBranch] using h
  have values (l : GammaZeroCosets N) :
      (fun w : ℍ ↦ planeFunction hn b (l.out⁻¹ • w)) = analyticJBranch hn l := by
    dsimp only [b]
    rw [planeFunction_polynomial]
    funext w
    change ((X : ℂ[X][X]).map _).eval _ = _
    simp only [Polynomial.map_X,eval_X]
    rfl
  have per (l : GammaZeroCosets N) : Periodic (analyticJBranch hn l ∘ ofComplex) (N:ℝ) :=
    values l ▸ plane_period hn l.out⁻¹ b
  have vanish := zero_of_cusp_germ hn ((branchInRing hn i).property.1.sub (branchInRing hn k).property.1)
    ((per i).sub (per k)) (by filter_upwards [same] with q h; exact sub_eq_zero.mpr h)
  apply analyticJBranch_injective hn
  exact sub_eq_zero.mp vanish

theorem polynomials_fixed (g : SL(2,ℤ)) (P : ℂ[X]) :
    branch hn g (algebraMap ℂ[X] K P) = branch hn 1 (algebraMap ℂ[X] K P) := by
  have co : algebraMap ℂ[X] K P = algebraMap B K (polynomial hn (C P)) := by
    rw [IsScalarTower.algebraMap_apply ℂ[X] B K]
    congr 1
    simp only [polynomial,coe_eval₂RingHom,eval₂_C]
    rfl
  apply Subtype.ext
  rw [co,polynomial_germ,polynomial_germ]
  apply Germ.coe_eq.mpr
  filter_upwards with w
  simp only [evaluateOnGammaZero,Polynomial.map_C,eval_C,coe_evalRingHom,analyticJ_invariant]

theorem base_fixed (g : SL(2,ℤ)) :
    (branch hn g).comp (rationalBase ℂ N hn.ne') = (branch hn 1).comp (rationalBase ℂ N hn.ne') := by
  apply IsFractionRing.ringHom_ext (A:=ℂ[X])
  intro P
  exact polynomials_fixed hn g P

theorem inverse_base_fixed (g : SL(2,ℤ)) :
    (branch hn g).comp (ReciprocalNormDegree.rationalToField ℂ N hn.ne') =
      (branch hn 1).comp (ReciprocalNormDegree.rationalToField ℂ N hn.ne') :=
  congrArg (·.comp (ReciprocalRatFunc.sigma ℂ).toRingHom) (base_fixed hn g)

end OggCES.J0.ComplexCusp
