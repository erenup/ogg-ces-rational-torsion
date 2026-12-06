module

public import OggCES.CompactClassScalarInjection
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement

/-! The actual geometric fiber at a rational closed point is counted by
the embeddings of its residue field, with one copy per embedding. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts FourierGalois CompactWeil
set_option backward.isDefEq.respectTransparency false
variable (N : ℕ) (hn : N ≠ 0)
local notation "C" => model ℚ N hn
local notation "Y" => model Constants N hn
local notation "T" => Spec (CommRingCat.of Constants)
local notation "ρ" => modelToRational Constants N hn
local notation "f" => modelToConstants Constants N hn
local notation "g" => modelToConstants ℚ N hn
local instance : IsProper (modelToConstants Constants N hn) := BinaryProj.model_proper Constants N hn
local instance : IsProper (modelToConstants ℚ N hn) := BinaryProj.model_proper ℚ N hn

theorem all_over (u : T ⟶ C) : u ≫ g = 𝟙 T ≫ constantProjection ℚ Constants := by
  rw [← Spec.map_preimage (u ≫ g),Category.id_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

def sectionsEquiv : {s : T ⟶ Y // s ≫ f = 𝟙 T} ≃ (T ⟶ C) where
  toFun s := s.val ≫ ρ
  invFun u := ⟨(model_scalar_square Constants N hn).lift u (𝟙 _) (all_over N hn u),
    (model_scalar_square Constants N hn).lift_snd ..⟩
  left_inv s := by
    apply Subtype.ext
    apply (model_scalar_square Constants N hn).hom_ext
    · exact (model_scalar_square Constants N hn).lift_fst ..
    · exact ((model_scalar_square Constants N hn).lift_snd ..).trans s.property.symm
  right_inv u := (model_scalar_square Constants N hn).lift_fst ..

def geometricData : closedPoints Y ≃ Σ p : C, (C).residueField p ⟶ CommRingCat.of Constants :=
  ((pointEquivClosedPoint f).symm.trans (sectionsEquiv N hn)).trans (Scheme.SpecToEquivOfField Constants C)

theorem geometricData_fst (y : closedPoints Y) : (geometricData N hn y).1 = (closedProjection Constants N hn y).val := by
  change ρ ((pointOfClosedPoint f y.val y.property) (IsLocalRing.closedPoint Constants)) = ρ y.val
  exact congrArg ρ (pointOfClosedPoint_apply f y.val y.property _)

def sigmaFiber {ι : Type} (B : ι → Type) (i : ι) : {x : (Σ j, B j) // x.1 = i} ≃ B i where
  toFun x := x.property ▸ x.val.2
  invFun b := ⟨⟨i,b⟩,rfl⟩
  left_inv x := by rcases x with ⟨⟨j,b⟩,h⟩; cases h; rfl
  right_inv _ := rfl

/-- Geometric points above x are the embeddings of κ(x) into ℚbar. -/
def fiberEmbeddings (x : closedPoints C) :
    {y : closedPoints Y // closedProjection Constants N hn y = x} ≃ ((C).residueField x.val →+* Constants) := by
  let a := (geometricData N hn).subtypeEquiv (p := fun y ↦ closedProjection Constants N hn y = x)
    (q := fun z ↦ z.1 = x.val) fun y ↦ by rw [geometricData_fst]; exact Subtype.ext_iff
  let b := sigmaFiber (fun p : C ↦ (C).residueField p ⟶ CommRingCat.of Constants) x.val
  let c : ((C).residueField x.val ⟶ CommRingCat.of Constants) ≃ ((C).residueField x.val →+* Constants) :=
    ⟨CommRingCat.Hom.hom,CommRingCat.ofHom,fun _ ↦ rfl,fun _ ↦ rfl⟩
  exact (a.trans b).trans c

theorem card_closed_fiber (x : closedPoints C) :
    Nat.card {y : closedPoints Y // closedProjection Constants N hn y = x} =
      residueDegree g x.val := by
  let := residueAlgebra g x.val
  let : FiniteDimensional ℚ ((C).residueField x.val) := Module.finite_of_finrank_pos (residueDegree_positive ℚ g x)
  let a := (fiberEmbeddings N hn x).trans (RingHom.equivRatAlgHom ((C).residueField x.val) Constants)
  exact (Nat.card_congr a).trans ((Fintype.card_eq_nat_card).symm.trans (AlgHom.card ℚ ((C).residueField x.val) Constants))

theorem geometric_degree_one (y : closedPoints Y) : residueDegree f y.val = 1 := by
  obtain ⟨s,rfl⟩ := (pointEquivClosedPoint f).surjective y
  exact residueDegree_section f s.val s.property

/-- Pullback to the algebraic closure preserves residue-field-weighted
degree, including for rational closed points of degree greater than one. -/
theorem degree_pullback (d : Weil C) :
    degree f (pullback Constants N hn d) = degree g d := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single x n =>
    let t := (finite_closed_fiber Constants N hn x).toFinset
    let d' := pullback Constants N hn (Finsupp.single x n)
    have hs : d'.support ⊆ t := by
      intro y hy
      apply (finite_closed_fiber Constants N hn x).mem_toFinset.mpr
      by_contra h
      exact (Finsupp.mem_support_iff.mp hy) (Finsupp.single_eq_of_ne h)
    have ht : ∀ y ∈ t, d' y = n := by
      intro y hy
      change (Finsupp.single x n) (closedProjection Constants N hn y) = n
      rw [show closedProjection Constants N hn y = x from
        (finite_closed_fiber Constants N hn x).mem_toFinset.mp hy,Finsupp.single_eq_same]
    have hcard : t.card = residueDegree g x.val := by
      exact (Set.ncard_eq_toFinset_card _ (finite_closed_fiber Constants N hn x)).symm.trans (card_closed_fiber N hn x)
    change degree f d' = _
    rw [degree,Finsupp.weight_apply,Finsupp.sum_of_support_subset d' hs]
    · calc
        _ = ∑ y ∈ t, n := Finset.sum_congr rfl fun y hy ↦ by simp [ht y hy,geometric_degree_one N hn y]
        _ = _ := by simp [degree,Finsupp.weight_apply,hcard,mul_comm]
    · simp

/-- The map of degree-zero Weil divisor classes is defined on the
actual kernels of degree on the two compact curves. -/
def degreeZeroPullback : degreeZeroClasses ℚ N hn →+ degreeZeroClasses Constants N hn :=
  ((classPullback N hn).comp (degreeZeroClasses ℚ N hn).subtype).codRestrict _ fun c ↦ by
    obtain ⟨d,hd,eq⟩ := c.property
    refine ⟨pullback Constants N hn d,?_,?_⟩
    · change degree f _ = 0
      exact (degree_pullback N hn d).trans hd
    · change _ = classPullback N hn c.val
      rw [← eq]; rfl

theorem degreeZeroPullback_injective : Function.Injective (degreeZeroPullback N hn) := by
  intro c d h
  exact Subtype.ext (classPullback_injective N hn (congrArg Subtype.val h))

end OggCES.J0.CompactChart
