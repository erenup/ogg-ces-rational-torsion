import OggCES.PlaneNormalization
import Mathlib.RingTheory.Trace.Basic

/-! Exact base change of the normalized Fourier algebra along algebraic extensions
of the field of constants. -/

section
noncomputable section

namespace OggCES.J0.FiniteNormalizationBaseChange

open FourierBaseChange GlobalTate FourierGalois PlaneNormalization
open scoped Polynomial TensorProduct
attribute [local instance] GlobalTate.polyAlg

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)

local notation "K" => field ℚ N hN
local notation "E" => field L N hN

local instance constantsOnK : Algebra ℚ K := (field ℚ N hN).toSubalgebra.algebra

local instance rationalAlg : Algebra K E := (rationalInclusion L N hN).toAlgebra
local instance : CharZero E := charZero_of_injective_ringHom (f := algebraMap L E) (algebraMap L E).injective
local instance : CharZero K := charZero_of_injective_ringHom (f := algebraMap ℚ K) (algebraMap ℚ K).injective

local instance : @IsScalarTower ℚ K E (constantsOnK N hN).toSMul (rationalAlg L N hN).toSMul
    (inferInstance : Algebra ℚ E).toSMul := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
local instance : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

/-- Extension of rational Fourier functions by constants, written with the
rational function field as the scalar ring. -/
def tensorFieldMap : K ⊗[ℚ] L →ₐ[K] E :=
  AlgHom.liftEquiv ℚ K L E (IsScalarTower.toAlgHom ℚ L E)

theorem tensorFieldMap_pure (f : K) (c : L) :
    tensorFieldMap L N hN (f ⊗ₜ[ℚ] c) = rationalInclusion L N hN f * algebraMap L E c := rfl

theorem tensorFieldMap_injective : Function.Injective (tensorFieldMap L N hN) := by
  let A := (field ℚ N hN).toSubalgebra
  let flip := Algebra.TensorProduct.comm ℚ K L
  have eqn (t : K ⊗[ℚ] L) :
      ((tensorFieldMap L N hN t : E) : LaurentSeries L) = realize L A (flip t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f c =>
      change ((tensorFieldMap L N hN (f ⊗ₜ[ℚ] c) : E) : LaurentSeries L) = realize L A (c ⊗ₜ[ℚ] f)
      rw [tensorFieldMap_pure, realize_tmul, ← HahnSeries.C_mul_eq_smul, ← LaurentSeries.algebraMap_apply]
      exact mul_comm _ _
    | add a b ha hb =>
      have add : tensorFieldMap L N hN (a + b) =
          tensorFieldMap L N hN a + tensorFieldMap L N hN b :=
        map_add (tensorFieldMap L N hN).toRingHom a b
      rw [add, IntermediateField.coe_add,
        map_add flip a b, map_add (realize L A) (flip a) (flip b), ha, hb]
  intro a b h
  exact flip.injective (realize_injective L A ((eqn a).symm.trans ((congrArg Subtype.val h).trans (eqn b))))

theorem tensorFieldMap_surjective [Algebra.IsAlgebraic ℚ L] : Function.Surjective (tensorFieldMap L N hN) := by
  let f := tensorFieldMap L N hN
  let : Algebra.IsIntegral K f.range := Algebra.IsIntegral.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Algebra.IsAlgebraic K f.range := ⟨fun x ↦ (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  let T : IntermediateField K E := Algebra.IsAlgebraic.toIntermediateField f.range
  have hT : T.toSubfield = ⊤ := by
    apply top_unique
    rw [← constants_generate L N hN, Subfield.closure_le]
    rintro _ (⟨x,rfl⟩ | ⟨c,rfl⟩)
    · exact T.algebraMap_mem x
    · change ∃ t, tensorFieldMap L N hN t = _
      exact ⟨1 ⊗ₜ[ℚ] c, by rw [tensorFieldMap_pure, map_one, one_mul]⟩
  intro x
  exact (show x ∈ T.toSubfield from hT ▸ trivial)

/-- The compositum is the full tensor product of the two fields. -/
def tensorFieldEquiv [Algebra.IsAlgebraic ℚ L] : K ⊗[ℚ] L ≃ₐ[K] E :=
  AlgEquiv.ofBijective _ ⟨tensorFieldMap_injective L N hN, tensorFieldMap_surjective L N hN⟩

theorem tensorFieldEquiv_pure [Algebra.IsAlgebraic ℚ L] (f : K) (c : L) :
    tensorFieldEquiv L N hN (f ⊗ₜ[ℚ] c) = rationalInclusion L N hN f * algebraMap L E c :=
  (AlgEquiv.ofBijective_apply (tensorFieldMap L N hN)
    ⟨tensorFieldMap_injective L N hN, tensorFieldMap_surjective L N hN⟩ (f ⊗ₜ[ℚ] c)).trans
    (tensorFieldMap_pure L N hN f c)

local instance finiteCompositum [FiniteDimensional ℚ L] : FiniteDimensional K E :=
  Module.Finite.of_surjective (tensorFieldEquiv L N hN).toLinearMap (tensorFieldEquiv L N hN).surjective

/-- Traces of pure constants agree with the trace before extending the rational
function field. -/
theorem trace_constant [FiniteDimensional ℚ L] (c : L) :
    Algebra.trace K E (algebraMap L E c) = algebraMap ℚ K (Algebra.trace ℚ L c) := by
  have h : tensorFieldEquiv L N hN (1 ⊗ₜ[ℚ] c) = algebraMap L E c := by
    rw [tensorFieldEquiv_pure, map_one, one_mul]
  rw [← h, Algebra.trace_eq_of_algEquiv, Algebra.trace_apply, ← Algebra.baseChange_lmul,
    LinearMap.trace_baseChange, Algebra.trace_apply]

attribute [local instance] Polynomial.algebra

local instance rationalPoly : Algebra ℚ[X] E :=
  ((rationalInclusion L N hN).comp (polynomialBase ℚ N hN)).toAlgebra

local instance rationalPolyTower : IsScalarTower ℚ[X] K E := IsScalarTower.of_algebraMap_eq' rfl
local instance extendPolyTower : IsScalarTower ℚ[X] L[X] E :=
  IsScalarTower.of_algebraMap_eq' (rational_square L N hN).symm

/-- The rational trace of a regular function lies on the rational affine
normalization. -/
theorem trace_regular [FiniteDimensional ℚ L] (x : regular L N hN) :
    IsIntegral ℚ[X] (Algebra.trace K E x.val) := by
  apply Algebra.isIntegral_trace
  exact isIntegral_trans x.val x.property

/-- Every regular function is a finite linear combination of rational regular
functions with coefficients in the constant field. -/
theorem tensorInclusion_surjective [FiniteDimensional ℚ L] : Function.Surjective (tensorInclusion L N hN) := by
  classical
  let b := Module.finBasis ℚ L
  let B := (b.baseChange K).map (tensorFieldEquiv L N hN).toLinearEquiv
  have B_apply (i) : B i = algebraMap L E (b i) := by
    change tensorFieldEquiv L N hN ((b.baseChange K) i) = _
    rw [Module.Basis.baseChange_apply, tensorFieldEquiv_pure, map_one, one_mul]
  intro x
  have coord (i) : Algebra.trace K E (algebraMap L E (b.traceDual i) * x.val) = B.repr x.val i := by
    let f := (Algebra.trace K E).comp (Algebra.lmul K E (algebraMap L E (b.traceDual i)))
    have h : f = B.coord i := by
      apply B.ext
      intro j
      change Algebra.trace K E (algebraMap L E (b.traceDual i) * B j) = B.repr (B j) i
      rw [B_apply j, ← map_mul, trace_constant, b.trace_traceDual_mul]
      rw [← B_apply j, B.repr_self_apply]
      split <;> simp_all
    exact DFunLike.congr_fun h x.val
  have integral (i) : IsIntegral ℚ[X] (B.repr x.val i) := by
    rw [← coord i]
    exact trace_regular L N hN (algebraMap L (regular L N hN) (b.traceDual i) * x)
  let a i : regular ℚ N hN := ⟨B.repr x.val i, integral i⟩
  refine ⟨∑ i, b i ⊗ₜ[ℚ] a i, ?_⟩
  apply Subtype.ext
  change (regular L N hN).val (tensorInclusion L N hN _) = _
  rw [map_sum, map_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (B.sum_repr x.val)
  rw [tensorInclusion_pure, Algebra.smul_def, B_apply, Algebra.smul_def]
  exact mul_comm _ _

/-- Normalization commutes with every finite extension of the constant field. -/
def normalizationEquiv [FiniteDimensional ℚ L] : L ⊗[ℚ] (regular ℚ N hN) ≃ₐ[L] regular L N hN :=
  AlgEquiv.ofBijective _ ⟨tensorInclusion_injective L N hN, tensorInclusion_surjective L N hN⟩

section FiniteSubextension

variable (M : Type*) [Field M] [CharZero M] [FiniteDimensional ℚ M] (u : M →+* L)

def includeFunctions : field M N hN →ₐ[K] E :=
  (tensorFieldMap L N hN).comp
    ((Algebra.TensorProduct.map (AlgHom.id K K) u.toRatAlgHom).comp
      (tensorFieldEquiv M N hN).symm.toAlgHom)

theorem includeFunctions_constant (c : M) :
    includeFunctions L N hN M u (algebraMap M (field M N hN) c) = algebraMap L E (u c) := by
  have h : tensorFieldEquiv M N hN (1 ⊗ₜ[ℚ] c) = algebraMap M (field M N hN) c := by
    rw [tensorFieldEquiv_pure, map_one, one_mul]
  rw [← h]
  simp only [includeFunctions, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [tensorFieldMap_pure, map_one, one_mul]
  rfl

/-- A regular function that belongs to a finite constant subextension is
spanned by rational regular functions as soon as it is integral over ℚ[j]. -/
theorem includeFunctions_regular (y : field M N hN)
    (hy : IsIntegral ℚ[X] (includeFunctions L N hN M u y)) :
    ∃ t : L ⊗[ℚ] (regular ℚ N hN), (tensorInclusion L N hN t).val = includeFunctions L N hN M u y := by
  let g := includeFunctions L N hN M u
  have int : IsIntegral ℚ[X] y := (isIntegral_algHom_iff (g.restrictScalars ℚ[X]) g.injective).mp hy
  let a : regular M N hN := ⟨y,int.tower_top⟩
  obtain ⟨t,ht⟩ := tensorInclusion_surjective M N hN a
  have step (z : M ⊗[ℚ] (regular ℚ N hN)) :
      ∃ v : L ⊗[ℚ] (regular ℚ N hN), (tensorInclusion L N hN v).val =
        g (tensorInclusion M N hN z).val := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul c r =>
      refine ⟨u c ⊗ₜ[ℚ] r, ?_⟩
      rw [tensorInclusion_pure, tensorInclusion_pure, Algebra.smul_def, Algebra.smul_def]
      change algebraMap L E _ * rationalInclusion L N hN r.val =
        g (algebraMap M (field M N hN) _ * algebraMap K (field M N hN) r.val)
      rw [map_mul, g.commutes, includeFunctions_constant]
      rfl
    | add z w hz hw =>
      obtain ⟨a,ha⟩ := hz
      obtain ⟨b,hb⟩ := hw
      exact ⟨a + b, by rw [map_add, map_add]; change _ + _ = g (_ + _); rw [map_add, ha, hb]⟩
  obtain ⟨v,hv⟩ := step t
  rw [ht] at hv
  exact ⟨v,hv⟩

end FiniteSubextension

/-- Exact base change of the affine normalization for every algebraic extension
of the constant field, including the full algebraic closure of ℚ. -/
theorem algebraic_tensorInclusion_surjective [Algebra.IsAlgebraic ℚ L] :
    Function.Surjective (tensorInclusion L N hN) := by
  classical
  intro x
  have hx : IsIntegral ℚ[X] x.val := isIntegral_trans x.val x.property
  obtain ⟨t,ht⟩ := tensorFieldMap_surjective L N hN x.val
  obtain ⟨k,f,c,rfl⟩ := t.exists_sum_tmul_eq
  let M := IntermediateField.adjoin ℚ (Set.range c)
  let : FiniteDimensional ℚ M :=
    IntermediateField.finiteDimensional_adjoin (fun t _ ↦ Algebra.IsIntegral.isIntegral t)
  let c' (i : Fin k) : M := ⟨c i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  let y : field M N hN := ∑ i, algebraMap K (field M N hN) (f i) * algebraMap M _ (c' i)
  let g := includeFunctions L N hN M M.subtype
  have e : g y = x.val := by
    change g (∑ _, _) = _
    rw [← ht, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have constant : g (algebraMap M (field M N hN) (c' i)) = algebraMap L E (c i) :=
      includeFunctions_constant L N hN M M.subtype (c' i)
    rw [tensorFieldMap_pure, map_mul, g.commutes, constant]
    rfl
  obtain ⟨v,hv⟩ := includeFunctions_regular L N hN M M.subtype y (e ▸ hx)
  exact ⟨v,Subtype.ext (hv.trans e)⟩

def algebraicNormalizationEquiv [Algebra.IsAlgebraic ℚ L] :
    L ⊗[ℚ] (regular ℚ N hN) ≃ₐ[L] regular L N hN :=
  AlgEquiv.ofBijective _ ⟨tensorInclusion_injective L N hN, algebraic_tensorInclusion_surjective L N hN⟩

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The scheme-theoretic algebraic change of constants of the rational
normalized affine model is the normalized affine model over the new field. -/
def affineBaseChange (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (N : ℕ) (hN : N ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (regular ℚ N hN)))) ≅
      Spec (.of (regular k N hN)) :=
  AlgebraicGeometry.pullbackSpecIso ℚ k (regular ℚ N hN) ≪≫
    Scheme.Spec.mapIso (algebraicNormalizationEquiv k N hN).symm.toRingEquiv.toCommRingCatIso.op

end OggCES.J0.FiniteNormalizationBaseChange
