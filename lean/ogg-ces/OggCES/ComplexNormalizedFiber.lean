import OggCES.ComplexNormalizedBranches
import OggCES.HeckeBranchPolynomial

/-! Complex points of the affine normalization above any finite j-value.
The specialization argument retains all branches above a multiple plane root. -/

section
noncomputable section
namespace OggCES.J0.ComplexNormalizedPoint
open Function Filter UpperHalfPlane Polynomial PlaneNormalization ComplexFourier
open GlobalTate FourierBaseChange DiscCenter HeckeBranches
open scoped MatrixGroups Polynomial Topology Manifold
attribute [local instance] planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable PlaneNormalization.polynomialOnPlane PlaneNormalization.planeTower
variable {N : ℕ} (hn : 0<N)
local notation "K" => field ℂ N hn.ne'
local notation "B" => plane ℂ N hn.ne'
local notation "Reg" => regular ℂ N hn.ne'

def pointBase : ℂ[X] →+* Reg := (planeInclusion hn).comp ((polynomial hn).comp C)

theorem pointBase_val (P : ℂ[X]) : (pointBase hn P).val = algebraMap ℂ[X] K P := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] B K]
  change algebraMap B K (polynomial hn (C P)) = _
  congr 1
  simp only [polynomial,coe_eval₂RingHom,eval₂_C]
  rfl

theorem pointBase_specialization (s : Reg →ₐ[ℂ] ℂ) :
    s.toRingHom.comp (pointBase hn) = evalRingHom (s (pointBase hn X)) := by
  apply Polynomial.ringHom_ext' _ (by simp)
  apply RingHom.ext
  intro c
  have hc : pointBase hn (C c) = algebraMap ℂ Reg c := by
    apply Subtype.ext
    rw [pointBase_val]
    exact polynomialBase_C ℂ N hn.ne' c
  change s (pointBase hn (C c)) = (C c).eval _
  rw [hc,s.commutes,eval_C,Algebra.algebraMap_self_apply]

theorem evaluation_base (z : ℍ) :
    (evaluation hn z).toRingHom.comp (pointBase hn) = evalRingHom (analyticJ z) := by
  rw [pointBase_specialization]
  congr 1
  have h : polynomial hn (C X) = PlaneNormalization.first ℂ N hn.ne' := by simp [polynomial]
  change evaluation hn z (planeInclusion hn (polynomial hn (C X))) = _
  rw [h]
  exact (plane_coordinates hn z).1

variable (z : ℍ)
local notation "V" => Valuation.valuationSubring (germValuation (z:ℂ))

def polynomialGerm : ℂ[X] →+* V :=
  (((realization hn z).comp (regular ℂ N hn.ne').val.toRingHom).codRestrict _ (bounded hn z)).comp (pointBase hn)

private theorem polynomialGerm_val :
    (ValuationSubring.subtype V).comp (polynomialGerm hn z) =
      (baseGerm hn z).comp (algebraMap ℂ[X] (RatFunc ℂ)) := by
  apply RingHom.ext
  intro P
  change realization hn z (pointBase hn P).val = realization hn z _
  rw [pointBase_val,IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) K]

theorem branch_bounded (i : GammaZeroCosets N) (a : Reg) :
    germValuation (z:ℂ) (orbitGerm hn z i a.val) ≤ 1 := by
  let v := (germValuation (z:ℂ)).comap (orbitGerm hn z i)
  apply bounded_integral_closure (A:=B) v _ ((SetLike.ext_iff.mp (normalization_eq ℂ N hn.ne') _).mp a.property)
  intro b
  change germValuation (z:ℂ) (complex hn z i.out⁻¹ (algebraMap B K b)) ≤ 1
  rw [complex_regular]
  have holo := (UpperHalfPlane.mdifferentiable_iff.mp (transform_holo hn i.out⁻¹ b)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  exact (expNegOrder_anti holo.meromorphicOrderAt_nonneg).trans_eq rfl

def branchValue (i : GammaZeroCosets N) (a : Reg) : V := ⟨_,branch_bounded hn z i a⟩

theorem branch_residue (i : GammaZeroCosets N) (a : Reg) :
    residueMap (z:ℂ) (branchValue hn z i a) = evaluation hn (i.out⁻¹ • z) a :=
  TatePoint.unique_limit _ (residueValue_spec _ _) (transformed_limit hn z i.out⁻¹ a)

variable [NeZero N]
local instance : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex

theorem orbit_minpoly_dvd (a : Reg) :
    (minpoly ℂ[X] a.val).map (polynomialGerm hn z) ∣ ∏ i : GammaZeroCosets N, (X - C (branchValue hn z i a)) := by
  classical
  let inc := (germValuation (z:ℂ)).valuationSubring.subtype
  apply (map_dvd_map inc Subtype.val_injective ((minpoly.monic a.property).map _)).mp
  rw [Polynomial.map_map,polynomialGerm_val,← Polynomial.map_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) a.property]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have size : Fintype.card (GammaZeroCosets N) = Module.finrank (RatFunc ℂ) K := by
    rw [ModularEquation.field_degree_minpoly hn ℂ,ModularEquation.complex_minpoly_degree hn,Nat.card_eq_fintype_card]
  have d := minpoly.dvd (RatFunc ℂ) a.val (Algebra.aeval_self_charpoly_lmul (R:=RatFunc ℂ) a.val)
  have m := Polynomial.map_dvd (baseGerm hn z) d
  rw [charpoly_product (baseGerm hn z) (orbitGerm hn z) (fixed_base hn z) (orbitGerm_injective hn z) size] at m
  exact m

theorem point_value_in_fiber (s : Reg →ₐ[ℂ] ℂ) (fiber : s (pointBase hn X) = analyticJ z) (a : Reg) :
    ∃ i : GammaZeroCosets N, s a = evaluation hn (i.out⁻¹ • z) a := by
  classical
  let P := minpoly ℂ[X] a.val
  have ann : P.eval₂ (pointBase hn) a = 0 := by
    apply (show Injective (regular ℂ N hn.ne').val from Subtype.val_injective)
    change (regular ℂ N hn.ne').val.toRingHom (P.eval₂ (pointBase hn) a) = 0
    rw [Polynomial.hom_eval₂]
    have eq : (regular ℂ N hn.ne').val.toRingHom.comp (pointBase hn) = algebraMap ℂ[X] K :=
      RingHom.ext (pointBase_val hn)
    rw [eq]
    exact minpoly.aeval ℂ[X] a.val
  have root := congrArg s.toRingHom ann
  rw [map_zero,Polynomial.hom_eval₂,pointBase_specialization,fiber,eval₂_eq_eval_map] at root
  have d := Polynomial.map_dvd (residueMap (z:ℂ)) (orbit_minpoly_dvd hn z a)
  have spec : (residueMap (z:ℂ)).comp (polynomialGerm hn z) = evalRingHom (analyticJ z) := evaluation_base hn z
  rw [Polynomial.map_map,spec] at d
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,branch_residue] at d
  have vanish := Polynomial.IsRoot.dvd (show (P.map (evalRingHom (analyticJ z))).IsRoot (s a) from root) d
  change (∏ i : GammaZeroCosets N, (X - C (evaluation hn (i.out⁻¹ • z) a))).eval (s a) = 0 at vanish
  rw [Polynomial.eval_prod] at vanish
  obtain ⟨i,_,eq⟩ := Finset.prod_eq_zero_iff.mp vanish
  exact ⟨i,sub_eq_zero.mp (by simpa using eq)⟩

theorem evaluation_surjective : Surjective (evaluation hn) := by
  classical
  intro s
  obtain ⟨w,hw⟩ := analyticJ_surjective (s (pointBase hn X))
  by_contra! absent
  have separated (i : GammaZeroCosets N) :
      ∃ b : Reg, evaluation hn (i.out⁻¹ • w) b = 0 ∧ s b ≠ 0 := by
    have ne := absent (i.out⁻¹ • w)
    obtain ⟨a,ha⟩ : ∃ a : Reg, evaluation hn (i.out⁻¹ • w) a ≠ s a := by
      by_contra! all
      exact ne (AlgHom.ext all)
    refine ⟨a-algebraMap ℂ Reg (evaluation hn (i.out⁻¹ • w) a),?_,?_⟩
    · simp
    · simpa only [map_sub,s.commutes,Algebra.algebraMap_self_apply,sub_ne_zero] using ha.symm
  choose b hb nz using separated
  obtain ⟨i,eq⟩ := point_value_in_fiber hn w s hw.symm (∏ i, b i)
  rw [map_prod,map_prod] at eq
  have zero : (∏ k, evaluation hn (i.out⁻¹ • w) (b k)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hb i)
  rw [zero] at eq
  exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nz i) eq

end OggCES.J0.ComplexNormalizedPoint
