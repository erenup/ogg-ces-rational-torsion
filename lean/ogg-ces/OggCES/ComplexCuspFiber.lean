import OggCES.ComplexCuspOrbit
import OggCES.ComplexCuspSpecialization

/-! All geometric points of the normalization above (1/j=0) arise from cusp germs. -/

section
noncomputable section
namespace OggCES.J0.ComplexCusp
open Function Filter Polynomial UpperHalfPlane DiscCenter NormalizedCharts GlobalTate
open HeckeBranches ReciprocalNormDegree FourierBaseChange
open scoped MatrixGroups Polynomial Topology
attribute [local instance] ReciprocalNormDegree.functionFieldStructure ReciprocalNormDegree.constants
  inverseToField invRatAlg invPolyAlg invRingAlg invTowerRat invTowerRing invFiniteK invFiniteRing
  invRatModule invFieldModule
set_option synthInstance.maxHeartbeats 1800
set_option maxHeartbeats 160000
variable {N : ℕ} (hn : 0<N)
local notation "FF" => field ℂ N hn.ne'
local notation "RR" => reciprocalChart ℂ N hn.ne'
local instance (n : ℕ) (nz : n≠0) : CommRing (reciprocalChart ℂ n nz) := (reciprocalChart ℂ n nz).toCommRing
local instance (n : ℕ) (nz : n≠0) : Algebra ℂ[X] (reciprocalChart ℂ n nz) := invRingAlg ℂ n nz
local instance (n : ℕ) (nz : n≠0) : Module ℂ[X] (reciprocalChart ℂ n nz) := (invRingAlg ℂ n nz).toModule
local instance (n : ℕ) (nz : n≠0) : Module.Finite ℂ[X] (reciprocalChart ℂ n nz) := invFiniteRing ℂ n nz
local instance (n : ℕ) (nz : n≠0) : Algebra (reciprocalChart ℂ n nz) (field ℂ n nz) := inverseToField ℂ n nz
local instance (n : ℕ) (nz : n≠0) : IsScalarTower ℂ[X] (reciprocalChart ℂ n nz) (field ℂ n nz) := invTowerRing ℂ n nz

def inversePointBase : ℂ[X] →+* RR := polynomialToRing ℂ N hn.ne'
local notation "base" => inversePointBase hn
local notation "invj" => normalizedCoordinate ℂ (NormalizedCharts.parameter ℂ N hn.ne')⁻¹
local notation "V" => Valuation.valuationSubring (germValuation (0:ℂ))

def boundedBranch (g : SL(2,ℤ)) : RR →+* V :=
  (((branch hn g).comp (reciprocalChart ℂ N hn.ne').val.toRingHom).codRestrict _ (reciprocal_bounded hn g))

theorem inverse_base_specialization (s : RR →ₐ[ℂ] ℂ) :
    s.toRingHom.comp base = evalRingHom (s invj) := by
  apply Polynomial.ringHom_ext' _ (by
    change s (polynomialToRing ℂ N hn.ne' X) = X.eval (s invj)
    rw [polynomialToRing_X,eval_X])
  apply RingHom.ext
  intro c
  have eq : base (C c) = algebraMap ℂ RR c := by
    apply Subtype.ext
    change ((lineEquiv ℂ N hn.ne' (C c)).val : FF) = _
    rw [show lineEquiv ℂ N hn.ne' (C c) = algebraMap ℂ (line ℂ (NormalizedCharts.parameter ℂ N hn.ne')⁻¹) c from
      (lineEquiv ℂ N hn.ne').commutes c]
    rfl
  change s (base (C c)) = (C c).eval _
  rw [eq,s.commutes,eval_C,Algebra.algebraMap_self_apply]

def invPolynomialGerm : ℂ[X] →+* V := (boundedBranch hn 1).comp base

theorem invPolynomialGerm_val :
    (ValuationSubring.subtype V).comp (invPolynomialGerm hn) =
      ((branch hn 1).comp (rationalToField ℂ N hn.ne')).comp (algebraMap ℂ[X] (RatFunc ℂ)) := by
  apply RingHom.ext
  intro P
  exact congrArg (branch hn 1) (RingHom.congr_fun (polynomial_square ℂ N hn.ne') P)

theorem value_integral (a : RR) : IsIntegral ℂ[X] (a.val : FF) := by
  have i : IsIntegral ℂ[X] a := @IsIntegral.of_finite ℂ[X] RR _ _ (invRingAlg ℂ N hn.ne') (invFiniteRing ℂ N hn.ne') a
  apply IsIntegral.map_of_comp_eq (RingHom.id ℂ[X]) (reciprocalChart ℂ N hn.ne').val.toRingHom _ i
  exact (polynomial_square ℂ N hn.ne').symm

variable [NeZero N]
local instance : Fintype (GammaZeroCosets N) := Subgroup.fintypeQuotientOfFiniteIndex

theorem finrank_comp_aut {k L : Type*} [Field k] [Field L] (f : k →+* L) (τ : k ≃+* k) :
    @Module.finrank k L _ _ f.toAlgebra.toModule =
      @Module.finrank k L _ _ (f.comp τ.toRingHom).toAlgebra.toModule := by
  apply @Algebra.finrank_eq_of_equiv_equiv k L _ _ f.toAlgebra k L _ _
    (f.comp τ.toRingHom).toAlgebra τ.symm (RingEquiv.refl L)
  ext t
  exact congrArg f (τ.apply_symm_apply t)

theorem inverse_degree : Fintype.card (GammaZeroCosets N) = Module.finrank (RatFunc ℂ) FF := by
  apply Eq.trans _ (finrank_comp_aut (rationalBase ℂ N hn.ne') (ReciprocalRatFunc.sigma ℂ).toRingEquiv)
  exact (Nat.card_eq_fintype_card (α:=GammaZeroCosets N)).symm.trans
    ((ModularEquation.field_degree_minpoly hn ℂ).trans (ModularEquation.complex_minpoly_degree hn)).symm

theorem inverse_minpoly_dvd (a : RR) :
    (minpoly ℂ[X] a.val).map (invPolynomialGerm hn) ∣
      ∏ i : GammaZeroCosets N, (X - C (boundedBranch hn i.out⁻¹ a)) := by
  classical
  let : FiniteDimensional (RatFunc ℂ) FF := invFiniteK ℂ N hn.ne'
  let : Module.Free (RatFunc ℂ) FF := Module.Free.of_divisionRing (RatFunc ℂ) FF
  let : Algebra.IsIntegral (RatFunc ℂ) FF := Algebra.IsIntegral.of_finite (RatFunc ℂ) FF
  let : Algebra.IsSeparable (RatFunc ℂ) FF := Algebra.IsSeparable.of_integral (RatFunc ℂ) FF
  let inc := (germValuation (0:ℂ)).valuationSubring.subtype
  have int := value_integral hn a
  apply (map_dvd_map inc Subtype.val_injective ((minpoly.monic int).map _)).mp
  rw [Polynomial.map_map,invPolynomialGerm_val,← Polynomial.map_map,
    ← minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) int]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  let b := (branch hn 1).comp (rationalToField ℂ N hn.ne')
  have d := minpoly.dvd (RatFunc ℂ) a.val (Algebra.aeval_self_charpoly_lmul (R:=RatFunc ℂ) a.val)
  have m := Polynomial.map_dvd b d
  have prod := @charpoly_product (RatFunc ℂ) FF (germs (0:ℂ)) (GammaZeroCosets N) _ _ _ _ _ (invRatAlg ℂ N hn.ne')
    (invFiniteK ℂ N hn.ne') _ b (orbit hn) (fun i ↦ inverse_base_fixed hn i.out⁻¹) (orbit_injective hn) (inverse_degree hn) a.val
  rw [prod] at m
  exact m

theorem specialization_values (s : RR →ₐ[ℂ] ℂ) (zero : s invj=0) (a : RR) :
    ∃ i : GammaZeroCosets N, s a = specialization hn i.out⁻¹ a := by
  classical
  let P := minpoly ℂ[X] a.val
  have ann : P.eval₂ base a = 0 := by
    apply (show Injective (reciprocalChart ℂ N hn.ne').val from Subtype.val_injective)
    change (reciprocalChart ℂ N hn.ne').val.toRingHom (P.eval₂ base a) = 0
    rw [Polynomial.hom_eval₂]
    have eq : (reciprocalChart ℂ N hn.ne').val.toRingHom.comp base = algebraMap ℂ[X] FF := polynomial_square ℂ N hn.ne'
    rw [eq]
    exact minpoly.aeval ℂ[X] a.val
  have h := congrArg s.toRingHom ann
  rw [map_zero,Polynomial.hom_eval₂,inverse_base_specialization,zero,eval₂_eq_eval_map] at h
  have d := Polynomial.map_dvd (residueMap (0:ℂ)) (inverse_minpoly_dvd hn a)
  have res : (residueMap (0:ℂ)).comp (invPolynomialGerm hn) = evalRingHom 0 := by
    change (specialization hn 1).toRingHom.comp base = _
    rw [inverse_base_specialization,specialization_inverse]
  rw [Polynomial.map_map,res] at d
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at d
  have van := Polynomial.IsRoot.dvd (show (P.map (evalRingHom 0)).IsRoot (s a) from h) d
  change (∏ i : GammaZeroCosets N, (X - C (specialization hn i.out⁻¹ a))).eval (s a) = 0 at van
  rw [Polynomial.eval_prod] at van
  obtain ⟨i,_,eq⟩ := Finset.prod_eq_zero_iff.mp van
  exact ⟨i,sub_eq_zero.mp (by simpa using eq)⟩

theorem specialization_surjective (s : RR →ₐ[ℂ] ℂ) (zero : s invj=0) :
    ∃ g : SL(2,ℤ), specialization hn g=s := by
  classical
  by_contra! absent
  have sep (i : GammaZeroCosets N) : ∃ a : RR, specialization hn i.out⁻¹ a = 0 ∧ s a ≠ 0 := by
    obtain ⟨a,h⟩ : ∃ a : RR, specialization hn i.out⁻¹ a ≠ s a := by
      by_contra! same
      exact absent i.out⁻¹ (AlgHom.ext same)
    refine ⟨a - algebraMap ℂ RR (specialization hn i.out⁻¹ a),?_,?_⟩
    · simp
    · simpa only [map_sub,s.commutes,Algebra.algebraMap_self_apply,sub_ne_zero] using h.symm
  choose b hb nb using sep
  obtain ⟨i,e⟩ := specialization_values hn s zero (∏ i, b i)
  rw [map_prod,map_prod] at e
  have z := Finset.prod_eq_zero (s:=Finset.univ) (f:=fun k ↦ specialization hn i.out⁻¹ (b k)) (Finset.mem_univ i) (hb i)
  exact (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nb j) (e.trans z)

end OggCES.J0.ComplexCusp
