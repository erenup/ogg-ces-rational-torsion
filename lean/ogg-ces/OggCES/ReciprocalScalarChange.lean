import OggCES.NormalizedInfinityChart
import OggCES.FiniteNormalizationBaseChange

/-! Scalar extension of the reciprocal normalized chart and its intersection
with the finite j-chart. -/

section
noncomputable section

namespace OggCES.J0.NormalizedCharts

open FourierGalois FourierBaseChange GlobalTate
open scoped TensorProduct Polynomial

section Fractions

variable (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]

/-- Clearing powers on the normalized intersection writes a regular function
on one affine chart as a fraction of regular functions on the other. -/
theorem reciprocal_fractionField (a : F) (ha : a ≠ 0) [IsFractionRing (normalizedLine k a) F] :
    IsFractionRing (normalizedLine k a⁻¹) F := by
  let R := normalizedLine k a⁻¹
  let U := Subfield.closure (R.toSubring : Set F)
  have cover (t : normalizedLine k a) : t.val ∈ U := by
    let := lineToTorus k a
    let := torusTower k a
    have ht : IsIntegral (torus k a⁻¹) t.val := by
      rw [torus_inv]
      exact t.property.tower_top
    let := lineToTorus k a⁻¹
    let := torusTower k a⁻¹
    let := torus_away k a⁻¹ (inv_ne_zero ha)
    obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Rₘ := torus k a⁻¹) (Submonoid.powers (coordinate k a⁻¹)) t.val ht
    obtain ⟨n,hn⟩ := m.property
    have den : m.val.val ∈ U := Subfield.subset_closure (isIntegral_algebraMap (R := line k a⁻¹) (A := F) (x := m.val))
    have num : m.val.val * t.val ∈ U := Subfield.subset_closure hm
    have nz : m.val.val ≠ 0 := by rw [← hn]; exact pow_ne_zero n (inv_ne_zero ha)
    simpa [nz] using U.div_mem num den
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (normalizedLine k a) z
  obtain ⟨b,hb,d,hd,e⟩ := Subfield.mem_closure_iff.mp (U.div_mem (cover x) (cover y))
  rw [Subring.closure_eq] at hb hd
  exact ⟨⟨b,hb⟩,⟨d,hd⟩,e.symm⟩

end Fractions

section Coordinates

attribute [local instance] FiniteNormalizationBaseChange.constantsOnK

variable (L : Type*) [Field L] [CharZero L] (N : ℕ) (hN : N ≠ 0)
local notation "K" => field ℚ N hN
local notation "E" => field L N hN

local instance : CharZero E := charZero_of_injective_ringHom (f := algebraMap L E) (algebraMap L E).injective
local instance : CharZero K := charZero_of_injective_ringHom (f := algebraMap ℚ K) (algebraMap ℚ K).injective

local instance : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

variable (A : Subalgebra ℚ (field ℚ N hN))

def coefficientsOnChart {K0 E0 : Type*} [Field K0] [Field E0] [Algebra ℚ K0] [Algebra ℚ E0]
    (φ : K0 →+* E0) (A : Subalgebra ℚ K0) : A →ₐ[ℚ] E0 where
  toRingHom := φ.comp A.val.toRingHom
  commutes' := fun c ↦ DFunLike.congr_fun (Subsingleton.elim ((φ.comp A.val.toRingHom).comp
    (algebraMap ℚ A)) (algebraMap ℚ E0)) c

/-- The scalar-extension map on an arbitrary rational affine chart of the
Fourier field. -/
def chartMap : L ⊗[ℚ] A →ₐ[L] E :=
  AlgHom.liftEquiv ℚ L A E (coefficientsOnChart (K0 := ↑K) (E0 := ↑E) (rationalInclusion L N hN) A)

theorem chartMap_pure (c : L) (x : A) :
    chartMap L N hN A (c ⊗ₜ[ℚ] x) = algebraMap L E c * rationalInclusion L N hN x.val := rfl

theorem chartMap_injective : Function.Injective (chartMap L N hN A) := by
  let B := A.map (field ℚ N hN).val
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L)
    (A.equivMapOfInjective (field ℚ N hN).val Subtype.val_injective)
  have eqn (t : L ⊗[ℚ] A) : (chartMap L N hN A t).val = realize L B (e t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
      change (chartMap L N hN A (c ⊗ₜ[ℚ] x)).val = realize L B
        (c ⊗ₜ[ℚ] (A.equivMapOfInjective (field ℚ N hN).val Subtype.val_injective x))
      rw [chartMap_pure, realize_tmul, ← HahnSeries.C_mul_eq_smul, ← LaurentSeries.algebraMap_apply]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, IntermediateField.coe_add, hx, hy]
  intro x y h
  exact e.injective (realize_injective L B ((eqn x).symm.trans ((congrArg Subtype.val h).trans (eqn y))))

theorem rational_mem_image (a : A) : rationalInclusion L N hN a.val ∈ (chartMap L N hN A).range :=
  ⟨1 ⊗ₜ[ℚ] a, by
    change chartMap L N hN A (1 ⊗ₜ[ℚ] a) = _
    rw [chartMap_pure, map_one, one_mul]⟩

theorem image_fraction [IsFractionRing A K] : IsFractionRing (chartMap L N hN A).range E := by
  let T := (chartMap L N hN A).range
  let U := Subfield.closure (T.toSubring : Set E)
  have top : U = ⊤ := by
    apply top_unique
    rw [← constants_generate L N hN, Subfield.closure_le]
    rintro _ (⟨f,rfl⟩ | ⟨c,rfl⟩)
    · obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A f
      rw [map_div₀]
      exact U.div_mem (Subfield.subset_closure (rational_mem_image L N hN A a))
        (Subfield.subset_closure (rational_mem_image L N hN A b))
    · exact Subfield.subset_closure (T.algebraMap_mem c)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨u,hu,v,hv,e⟩ := Subfield.mem_closure_iff.mp (show x ∈ U from top ▸ trivial)
  rw [Subring.closure_eq] at hu hv
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,e.symm⟩

theorem image_normal [IsIntegrallyClosed A] : IsIntegrallyClosed (chartMap L N hN A).range := by
  let e := (Algebra.TensorProduct.comm ℚ A L).toRingEquiv
  let : IsDomain (L ⊗[ℚ] A) := Function.Injective.isDomain _ (chartMap_injective L N hN A)
  let : IsDomain (A ⊗[ℚ] L) := Function.Injective.isDomain e e.injective
  let := NormalBaseChange.tensor_normal ℚ A L
  let : IsIntegrallyClosed (L ⊗[ℚ] A) := IsIntegrallyClosed.of_equiv (R := A ⊗[ℚ] L) e
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective _ (chartMap_injective L N hN A)).toRingEquiv

/-- Normalization in the ambient function field, regarded as an algebra over
its constants. -/
abbrev normalizedAt (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] (s : Set F) :
    Subalgebra k F := (integralClosure (Algebra.adjoin k s) F).restrictScalars k

variable (s : Set (field ℚ N hN))

def baseCoordinates : Subalgebra L E := Algebra.adjoin L ((rationalInclusion L N hN) '' s)

theorem coordinate_mem {a : K} (ha : a ∈ Algebra.adjoin ℚ s) :
    rationalInclusion L N hN a ∈ baseCoordinates L N hN s := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin ⟨x,hx,rfl⟩
  | algebraMap c =>
    have e := DFunLike.congr_fun (Subsingleton.elim
      ((rationalInclusion L N hN).comp (algebraMap ℚ K))
      ((algebraMap L E).comp (Rat.castHom L))) c
    exact e ▸ (baseCoordinates L N hN s).algebraMap_mem (c : L)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem integral_mem {x : K} (hx : x ∈ normalizedAt ℚ s) :
    rationalInclusion L N hN x ∈ normalizedAt L ((rationalInclusion L N hN) '' s) := by
  let f := ((rationalInclusion L N hN).comp (Algebra.adjoin ℚ s).toSubring.subtype).codRestrict
    (baseCoordinates L N hN s).toSubring (fun z ↦ coordinate_mem L N hN s z.property)
  exact IsIntegral.map_of_comp_eq f (rationalInclusion L N hN) rfl hx

theorem chart_range [IsFractionRing (normalizedAt ℚ s) K] :
    (chartMap L N hN (normalizedAt ℚ s)).range =
      normalizedAt L ((rationalInclusion L N hN) '' s) := by
  let A := normalizedAt ℚ s
  let T := (chartMap L N hN A).range
  let B := baseCoordinates L N hN s
  let Z := normalizedAt L ((rationalInclusion L N hN) '' s)
  have bT : B ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩
    let c : Algebra.adjoin ℚ s := ⟨a,Algebra.subset_adjoin ha⟩
    exact rational_mem_image L N hN A ⟨c.val, isIntegral_algebraMap (R := Algebra.adjoin ℚ s) (A := K) (x := c)⟩
  let alg : Algebra B T := (Subalgebra.inclusion bT).toAlgebra
  let _ : SMul B T := alg.toSMul
  let _ : Module B T := @Algebra.toModule B T _ _ alg
  let : IsScalarTower B T E := IsScalarTower.of_algebraMap_eq' rfl
  let : IsFractionRing T E := image_fraction L N hN A
  let : IsIntegrallyClosed A := IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure (Algebra.adjoin ℚ s) K) K
  let : IsIntegrallyClosed T := image_normal L N hN A
  apply le_antisymm
  · rintro _ ⟨t,rfl⟩
    change chartMap L N hN A t ∈ Z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      rw [chartMap_pure]
      exact Z.mul_mem (Z.algebraMap_mem c) (integral_mem L N hN s a.property)
    | add x y hx hy => rw [map_add]; exact Z.add_mem hx hy
  · intro z hz
    have int : IsIntegral T z := (show IsIntegral B z from hz).tower_top
    obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
    exact hu ▸ u.property

/-- Exact change of constants for a normalized rational Fourier chart and its
specified coordinates. -/
def chartEquiv [IsFractionRing (normalizedAt ℚ s) K] :
    L ⊗[ℚ] (normalizedAt ℚ s) ≃ₐ[L] normalizedAt L ((rationalInclusion L N hN) '' s) :=
  (AlgEquiv.ofInjective _ (chartMap_injective L N hN (normalizedAt ℚ s))).trans
    (Subalgebra.equivOfEq _ _ (chart_range L N hN s))

theorem parameter_change : rationalInclusion L N hN (parameter ℚ N hN) = parameter L N hN := by
  apply Subtype.ext
  change coefficients L (polynomialBase ℚ N hN Polynomial.X).val = (polynomialBase L N hN Polynomial.X).val
  rw [polynomialBase_X, coefficients_asLaurent, polynomialBase_X]

abbrev reciprocalChart (k : Type*) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :=
  normalizedAt k ({(parameter k N hN)⁻¹} : Set (field k N hN))

abbrev intersectionChart (k : Type*) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :=
  normalizedAt k ({parameter k N hN, (parameter k N hN)⁻¹} : Set (field k N hN))

attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

theorem original_fraction : IsFractionRing (normalizedLine ℚ (parameter ℚ N hN)) K :=
  IsFractionRing.of_ringEquiv_left (finiteChartEquiv ℚ N hN).symm (fun _ ↦ rfl)

theorem inverse_fraction : IsFractionRing (reciprocalChart ℚ N hN) K := by
  let := original_fraction N hN
  exact reciprocal_fractionField ℚ _ (parameter_ne_zero ℚ N hN)

theorem intersection_fraction : IsFractionRing (intersectionChart ℚ N hN) K := by
  let a := parameter ℚ N hN
  let := original_fraction N hN
  let := lineToTorus ℚ a
  let := torusTower ℚ a
  apply IsFractionRing.of_field
  intro z
  obtain ⟨u,v,_,e⟩ := IsFractionRing.div_surjective (normalizedLine ℚ a) z
  have reg (w : normalizedLine ℚ a) : w.val ∈ intersectionChart ℚ N hN :=
    (show IsIntegral (torus ℚ a) w.val from w.property.tower_top)
  exact ⟨⟨u.val,reg u⟩, ⟨v.val,reg v⟩, e.symm⟩

/-- The reciprocal chart commutes with every extension of constants, with no
further integral closure required. -/
def reciprocalChartEquiv : L ⊗[ℚ] (reciprocalChart ℚ N hN) ≃ₐ[L] reciprocalChart L N hN :=
  letI := inverse_fraction N hN
  (chartEquiv L N hN {(parameter ℚ N hN)⁻¹}).trans (Subalgebra.equivOfEq _ _ (by
    rw [Set.image_singleton, map_inv₀, parameter_change]))

/-- The same coefficient map gives exact base change on the principal open
used for gluing the two charts. -/
def intersectionChartEquiv : L ⊗[ℚ] (intersectionChart ℚ N hN) ≃ₐ[L] intersectionChart L N hN :=
  letI := intersection_fraction N hN
  (chartEquiv L N hN {parameter ℚ N hN,(parameter ℚ N hN)⁻¹}).trans (Subalgebra.equivOfEq _ _ (by
    rw [Set.image_insert_eq, Set.image_singleton, map_inv₀, parameter_change]))

/-- Restriction on chart rings commutes with extending the constants, on
arbitrary elements of the tensor product. -/
theorem chartMap_inclusion (B : Subalgebra ℚ (field ℚ N hN)) (i : A ≤ B) (t : L ⊗[ℚ] A) :
    chartMap L N hN B ((Algebra.TensorProduct.map (AlgHom.id L L) (Subalgebra.inclusion i)) t) =
      chartMap L N hN A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => rw [Algebra.TensorProduct.map_tmul, chartMap_pure, chartMap_pure]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem reciprocal_le_intersection (k : Type*) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    reciprocalChart k N hN ≤ intersectionChart k N hN := by
  let a := parameter k N hN
  let := lineToTorus k a⁻¹
  let := torusTower k a⁻¹
  intro x hx
  change IsIntegral (torus k a) x
  rw [← torus_inv k a]
  exact (show IsIntegral (line k a⁻¹) x from hx).tower_top

theorem reciprocal_restriction (t : L ⊗[ℚ] (reciprocalChart ℚ N hN)) :
    intersectionChartEquiv L N hN
      ((Algebra.TensorProduct.map (AlgHom.id L L)
        (Subalgebra.inclusion (reciprocal_le_intersection ℚ N hN))) t) =
    Subalgebra.inclusion (reciprocal_le_intersection L N hN) (reciprocalChartEquiv L N hN t) := by
  apply Subtype.ext
  exact chartMap_inclusion L N hN _ _ _ t

theorem finite_le_intersection (k : Type*) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    PlaneNormalization.regular k N hN ≤ intersectionChart k N hN := by
  let a := parameter k N hN
  let := lineToTorus k a
  let := torusTower k a
  intro x hx
  have h : IsIntegral (line k a) x := (SetLike.ext_iff.mp (finiteChart_eq k N hN) x).mp hx
  exact (show IsIntegral (torus k a) x from h.tower_top)

/-- The two scalar-extended chart embeddings agree with the original gluing
maps into the common overlap ring. -/
theorem finite_restriction (t : L ⊗[ℚ] (PlaneNormalization.regular ℚ N hN)) :
    intersectionChartEquiv L N hN
      ((Algebra.TensorProduct.map (AlgHom.id L L)
        (Subalgebra.inclusion (finite_le_intersection ℚ N hN))) t) =
    Subalgebra.inclusion (finite_le_intersection L N hN) (PlaneNormalization.tensorInclusion L N hN t) := by
  apply Subtype.ext
  refine (chartMap_inclusion L N hN _ _ (finite_le_intersection ℚ N hN) t).trans ?_
  change chartMap L N hN (PlaneNormalization.regular ℚ N hN) t = (PlaneNormalization.tensorInclusion L N hN t).val
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c r =>
    rw [chartMap_pure, PlaneNormalization.tensorInclusion_pure, Algebra.smul_def]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, Subalgebra.coe_add, hx, hy]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- The reciprocal chart after change of constants is the corresponding
scheme-theoretic fiber product. -/
def reciprocalChartBaseChange (k : Type) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (reciprocalChart ℚ N hN)))) ≅
      Spec (.of (reciprocalChart k N hN)) :=
  AlgebraicGeometry.pullbackSpecIso ℚ k (reciprocalChart ℚ N hN) ≪≫
    Scheme.Spec.mapIso (reciprocalChartEquiv k N hN).symm.toRingEquiv.toCommRingCatIso.op

def intersectionBaseChange (k : Type) [Field k] [CharZero k] (N : ℕ) (hN : N ≠ 0) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (intersectionChart ℚ N hN)))) ≅
      Spec (.of (intersectionChart k N hN)) :=
  AlgebraicGeometry.pullbackSpecIso ℚ k (intersectionChart ℚ N hN) ≪≫
    Scheme.Spec.mapIso (intersectionChartEquiv k N hN).symm.toRingEquiv.toCommRingCatIso.op

end Coordinates

end OggCES.J0.NormalizedCharts
