module
public import OggCES.BoundaryWeilPlaces
public import OggCES.ReciprocalRatFunc

/-! Splitting the degree of a Weil divisor into the weighted finite and
infinite fibers of the map to the j-line. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate
open scoped Polynomial RatFunc
attribute [local instance] constantsOnAffine GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "a" => parameter k N hn
local notation "S" => reciprocalChart k N hn
local notation "C" => model k N hn
local notation "z" => normalizedCoordinate k a⁻¹

def inverseRestrict : Weil C →+ (HeightOneSpectrum S →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (inversePoint k N hn).injective

def boundaryDivisor (d : Weil C) : HeightOneSpectrum S →₀ ℤ := by
  classical
  exact (inverseRestrict k N hn d).filter fun v ↦ z ∈ v.asIdeal

theorem decompose (d : Weil C) : d =
    Finsupp.embDomain (finitePoint k N hn) (restrict k N hn d) +
      Finsupp.embDomain (inversePoint k N hn) (boundaryDivisor k N hn d) := by
  classical
  ext x
  rw [Finsupp.add_apply]
  by_cases h : x.val ∈ Set.range (affineOpen k N hn)
  · have hx : Finsupp.embDomain (inversePoint k N hn) (boundaryDivisor k N hn d) x = 0 := by
      by_cases hi : x ∈ Set.range (inversePoint k N hn)
      · obtain ⟨v,rfl⟩ := hi
        rw [Finsupp.embDomain_apply_self]
        exact Finsupp.filter_apply_neg _ _ fun h' ↦ ((boundary_iff k N hn v).mpr h') h
      · exact Finsupp.embDomain_of_notMem_range _ _ _ hi
    rw [hx,add_zero]
    obtain ⟨v,rfl⟩ := (in_finite_chart_iff k N hn x).mpr h
    rw [Finsupp.embDomain_apply_self]
    rfl
  · have hx := mt (in_finite_chart_iff k N hn x).mp h
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hx,zero_add]
    obtain ⟨v,rfl⟩ := exists_inversePoint k N hn x h
    rw [Finsupp.embDomain_apply_self]
    change (inverseRestrict k N hn d) v = ((inverseRestrict k N hn d).filter fun w ↦ z ∈ w.asIdeal) v
    exact (Finsupp.filter_apply_pos (fun w : HeightOneSpectrum S ↦ z ∈ w.asIdeal) (inverseRestrict k N hn d) ((boundary_iff k N hn v).mp h)).symm

theorem degree_extend_inverse (d : HeightOneSpectrum S →₀ ℤ) :
    degree (modelToConstants k N hn) (Finsupp.embDomain (inversePoint k N hn) d) =
      affineDegree k S d := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => simp [hd,he]
  | single w n =>
    rw [Finsupp.embDomain_single,affineDegree_single]
    simp [degree,Finsupp.weight_apply,inversePoint_degree]

theorem degree_with_boundary (d : Weil C) : degree (modelToConstants k N hn) d =
    affineDegree k (affineRing k N hn) (restrict k N hn d) + affineDegree k S (boundaryDivisor k N hn d) := by
  calc
    _ = _ := congrArg (degree (modelToConstants k N hn)) (decompose k N hn d)
    _ = _ := by rw [map_add,degree_extend_inverse,degree_extend_finite]

theorem degree_principal_with_boundary (u : Additive (C).functionFieldˣ) :
    degree (modelToConstants k N hn) (principal k N hn u) =
      (Algebra.norm (RatFunc k) (modelFunctionField k N hn u.toMul.val)).intDegree +
        affineDegree k S (boundaryDivisor k N hn (principal k N hn u)) := by
  rw [degree_with_boundary,finiteChart_degree_principal]

end OggCES.J0.CompactWeil
