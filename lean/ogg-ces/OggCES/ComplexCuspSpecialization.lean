import OggCES.ComplexCuspBranches
import OggCES.ComplexGermParameters
import OggCES.BoundaryWeilPlaces
import OggCES.AffineResidueComparison

/-! Specialization of the normalized reciprocal chart at every analytic
cusp, using the actual germ in the width-N parameter. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter Polynomial UpperHalfPlane ComplexFourier PlaneNormalization GlobalTate FourierBaseChange
open DiscCenter NormalizedCharts WithZero AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MatrixGroups Polynomial Topology
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "K" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'
local notation "R" => reciprocalChart ℂ N hn.ne'
local notation "jcoord" => NormalizedCharts.parameter ℂ N hn.ne'
local notation "V" => Valuation.valuationSubring (germValuation (0:ℂ))

def cuspVal (g : SL(2,ℤ)) := (germValuation (0:ℂ)).comap (branch hn g)

theorem branch_coordinate (g : SL(2,ℤ)) :
    (branch hn g jcoord).val = ((analyticJ ∘ parameterPoint N : ℂ → ℂ) : Germ (𝓝[≠] (0:ℂ)) ℂ) := by
  let b := polynomial hn (C X)
  have eq : jcoord = algebraMap B K b := by
    change algebraMap ℂ[X] K X = _
    rw [IsScalarTower.algebraMap_apply ℂ[X] B K]
    congr 1
    simp only [b,polynomial,coe_eval₂RingHom,eval₂_C]
    rfl
  rw [eq,branch_plane]
  change ((fun t : ℂ ↦ planeFunction hn (polynomial hn (C X)) (g • parameterPoint N t)) : Germ (𝓝[≠] (0:ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  apply Germ.coe_eq.mpr
  filter_upwards with t
  change ((C X : ℂ[X][X]).map _).eval _ = _
  simp only [Polynomial.map_C,eval_C,coe_evalRingHom,eval_X,Function.comp_apply,analyticJ_invariant]

theorem cuspVal_j (g : SL(2,ℤ)) : cuspVal hn g jcoord = exp (N:ℤ) := by
  have e := (analyticJ_dilate_cusp 1 N one_pos hn 1 (one_dvd _)).2
  have fl : (fun z : ℍ ↦ analyticJ (dilatePoint 1 one_pos ((1:SL(2,ℤ)) • z))) = analyticJ := by
    funext z
    simp only [one_smul]
    apply congrArg analyticJ
    apply UpperHalfPlane.ext
    simp [dilatePoint]
  rw [fl] at e
  have ord : meromorphicOrderAt (analyticJ ∘ parameterPoint N) 0 = (-(N:ℤ) : ℤ) := by
    rw [← meromorphicOrderAt_congr (parameter_germ N analyticJ),e]
    simp [dilatedCuspOrder]
  change expNegOrder (germOrder 0 (branch hn g jcoord).val) = _
  rw [branch_coordinate]
  change expNegOrder (meromorphicOrderAt (analyticJ ∘ parameterPoint N) 0) = _
  rw [ord,expNegOrder_coe,neg_neg]

theorem inverse_coordinate_small (g : SL(2,ℤ)) : cuspVal hn g jcoord⁻¹ < 1 := by
  rw [map_inv₀,cuspVal_j,← exp_neg,← exp_zero]
  exact exp_lt_exp.mpr (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hn))

theorem branch_constants (g : SL(2,ℤ)) (c : ℂ) :
    (branch hn g (algebraMap ℂ K c)).val = ((fun _ : ℂ ↦ c) : Germ (𝓝[≠] (0:ℂ)) ℂ) := by
  have eq : algebraMap ℂ K c = algebraMap B K (polynomial hn (C (C c))) := by
    simp only [polynomial,coe_eval₂RingHom,eval₂_C]
    rfl
  rw [eq,branch_plane]
  change ((fun t : ℂ ↦ planeFunction hn (polynomial hn (C (C c))) (g • parameterPoint N t)) : Germ (𝓝[≠] (0:ℂ)) ℂ) = _
  rw [planeFunction_polynomial]
  apply Germ.coe_eq.mpr
  filter_upwards with t
  change ((C (C c) : ℂ[X][X]).map _).eval _ = c
  simp

theorem reciprocal_bounded (g : SL(2,ℤ)) (a : R) : cuspVal hn g a.val ≤ 1 := by
  let v := cuspVal hn g
  have constants (c : ℂ) : v (algebraMap ℂ K c) ≤ 1 := by
    change expNegOrder (germOrder 0 (branch hn g (algebraMap ℂ K c)).val) ≤ 1
    rw [branch_constants]
    exact (expNegOrder_anti (analyticAt_const (v:=c) (x:=(0:ℂ))).meromorphicOrderAt_nonneg).trans_eq rfl
  let S : Subalgebra ℂ K := { v.valuationSubring.toSubring with algebraMap_mem' := constants }
  have inc : line ℂ jcoord⁻¹ ≤ S := Algebra.adjoin_le fun t (ht : t∈({jcoord⁻¹} : Set K)) ↦
    (Set.mem_singleton_iff.mp ht) ▸ (inverse_coordinate_small hn g).le
  exact bounded_integral_closure (A:=line ℂ jcoord⁻¹) v (fun b ↦ inc b.property) a.property

def specialization (g : SL(2,ℤ)) : R →ₐ[ℂ] ℂ where
  toRingHom := (residueMap (0:ℂ)).comp (((branch hn g).comp (reciprocalChart ℂ N hn.ne').val.toRingHom).codRestrict _ (reciprocal_bounded hn g))
  commutes' c := by
    apply TatePoint.unique_limit _ (residueValue_spec 0 _)
    change (branch hn g (algebraMap ℂ K c)).val.Tendsto (𝓝 c)
    rw [branch_constants]
    exact tendsto_const_nhds

theorem specialization_inverse (g : SL(2,ℤ)) :
    specialization hn g (normalizedCoordinate ℂ jcoord⁻¹) = 0 :=
  TatePoint.unique_limit _ (residueValue_spec 0 _) ((small_iff_tendsto _).mp (inverse_coordinate_small hn g))

def point (g : SL(2,ℤ)) : Spec (.of ℂ) ⟶ model ℂ N hn.ne' :=
  Spec.map (CommRingCat.ofHom (specialization hn g).toRingHom) ≫
    secondOpen ℂ jcoord (parameter_ne_zero ℂ N hn.ne')

theorem point_section (g : SL(2,ℤ)) : point hn g ≫ modelToConstants ℂ N hn.ne' = 𝟙 _ := by
  have structural : CompactWeil.inverseOpen ℂ N hn.ne' ≫ modelToConstants ℂ N hn.ne' =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
    colimit.ι_desc (constantCocone ℂ N hn.ne') WalkingSpan.right
  change (Spec.map _ ≫ CompactWeil.inverseOpen ℂ N hn.ne') ≫ _ = _
  rw [Category.assoc,structural,← Spec.map_comp]
  have id : CommRingCat.ofHom (algebraMap ℂ R) ≫ CommRingCat.ofHom (specialization hn g).toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext (specialization hn g).commutes)
  rw [id,Spec.map_id]

theorem point_outside (g : SL(2,ℤ)) :
    point hn g (IsLocalRing.closedPoint ℂ) ∉ Set.range (affineOpen ℂ N hn.ne') := by
  let v := Spec.map (CommRingCat.ofHom (specialization hn g).toRingHom) (IsLocalRing.closedPoint ℂ)
  change CompactWeil.inverseOpen ℂ N hn.ne' v ∉ _
  rw [CompactWeil.inverse_chart_range,not_not]
  change specialization hn g (normalizedCoordinate ℂ jcoord⁻¹) ∈ IsLocalRing.maximalIdeal ℂ
  rw [specialization_inverse]
  exact Ideal.zero_mem _

end OggCES.J0.ComplexCusp
