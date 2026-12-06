import OggCES.CompactValuationCenter
import OggCES.CompactPointOrders
import OggCES.DegeneracyPullback

/-! Pullback for a finite extension of rational modular function fields,
including ramification at the points of the compact normalized curves. -/

section
noncomputable section
namespace OggCES.J0.CompactFieldPullback
open AlgebraicGeometry IsDedekindDomain CompactWeil NormalizedCharts GlobalTate WithZero
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
local instance (n : ℕ) (h : n ≠ 0) : Field (field ℚ n h) := (field ℚ n h).toField
variable {M N : ℕ} (hm : M≠0) (hn : N≠0)
local notation "Km" => field ℚ M hm
local notation "Kn" => field ℚ N hn
local notation "Cm" => model ℚ M hm
local notation "Cn" => model ℚ N hn
local instance (a : ℕ) (ha : a≠0) : Algebra ℚ (field ℚ a ha) := (field ℚ a ha).toSubalgebra.algebra

private theorem restrict_nontrivial {E L : Type*} [Field E] [Field L] [Algebra E L]
    [Algebra.IsIntegral E L] (v : Valuation L ℤᵐ⁰) (t : L) (ht : v t = exp (-1:ℤ)) :
    ∃ y : E, y≠0 ∧ v (algebraMap E L y)<1 := by
  by_contra! no
  have bounded (c : E) : v (algebraMap E L c) ≤ 1 := by
    by_cases zero : c=0
    · simp [zero]
    · have h := no c⁻¹ (inv_ne_zero zero)
      rwa [map_inv₀,map_inv₀,one_le_inv₀ (by
        exact lt_of_le_of_ne zero_le ((map_ne_zero _).mpr ((map_ne_zero _).mpr zero)).symm)] at h
  have large := DiscCenter.bounded_integral_closure v bounded (Algebra.IsIntegral.isIntegral (R:=E) t⁻¹)
  rw [map_inv₀,ht,← exp_neg,neg_neg,← exp_zero,exp_le_exp] at large
  omega

variable (ι : field ℚ M hm →+* field ℚ N hn)
  (finite : letI := ι.toAlgebra; FiniteDimensional (field ℚ M hm) (field ℚ N hn))

include finite in
theorem above_order (w : closedPoints Cn) :
    ∃ (y : closedPoints Cm) (e : ℤ), 0 < e ∧ ∀ u : Kmˣ,
      fourierPrincipal ℚ N hn (Additive.ofMul (Units.map ι.toMonoidHom u)) w =
        e * fourierPrincipal ℚ M hm (Additive.ofMul u) y := by
  obtain ⟨s,q,rfl⟩ := CompactChart.cover ℚ N hn w
  let v := q.valuation Kn
  let _ := ι.toAlgebra
  let _ : FiniteDimensional Km Kn := finite
  obtain ⟨t,ht⟩ := q.valuation_exists_uniformizer Kn
  obtain ⟨a,na,small⟩ := restrict_nontrivial (E:=Km) v t ht
  let V := v.comap ι
  have c (b : ℚ) : V (algebraMap ℚ Km b) ≤ 1 := by
    let R := CompactChart.ring s ℚ N hn
    have eq : ι (algebraMap ℚ Km b) = algebraMap R Kn (algebraMap ℚ R b) := by
      change ι (algebraMap ℚ Km b) = algebraMap ℚ Kn b
      exact ι.toRatAlgHom.commutes b
    change v (ι (algebraMap ℚ Km b)) ≤ 1
    rw [eq]
    exact q.valuation_le_one _
  obtain ⟨y,e,pos,eq⟩ := CompactPlaces.exists_center hm V c na small
  exact ⟨y,e,pos,fun u ↦ (CompactChart.principal_order s ℚ N hn _ _).trans (eq u)⟩

def image (w : closedPoints Cn) := (above_order hm hn ι finite w).choose
def index (w : closedPoints Cn) := (above_order hm hn ι finite w).choose_spec.choose

theorem index_positive (w : closedPoints Cn) : 0 < index hm hn ι finite w :=
  (above_order hm hn ι finite w).choose_spec.choose_spec.1

theorem image_order (w : closedPoints Cn) (u : Kmˣ) :
    fourierPrincipal ℚ N hn (Additive.ofMul (Units.map ι.toMonoidHom u)) w =
      index hm hn ι finite w * fourierPrincipal ℚ M hm (Additive.ofMul u) (image hm hn ι finite w) :=
  (above_order hm hn ι finite w).choose_spec.choose_spec.2 u

/-- The normalized center and its ramification index are determined by
the restricted orders, independently of a chart or a uniformizer. -/
theorem unique_image_index (w : closedPoints Cn) (P : closedPoints Cm) (e : ℤ)
    (pos : 0<e) (h : ∀ u : Kmˣ,
      fourierPrincipal ℚ N hn (Additive.ofMul (Units.map ι.toMonoidHom u)) w =
        e * fourierPrincipal ℚ M hm (Additive.ofMul u) P) :
    image hm hn ι finite w=P ∧ index hm hn ι finite w=e := by
  let x := image hm hn ι finite w
  let a := index hm hn ι finite w
  have compare (u : Kmˣ) :
      a * fourierPrincipal ℚ M hm (Additive.ofMul u) x =
      e * fourierPrincipal ℚ M hm (Additive.ofMul u) P :=
    (image_order hm hn ι finite w u).symm.trans (h u)
  obtain ⟨u,hu⟩ := CompactPlaces.point_uniformizer hm x
  obtain ⟨t,ht⟩ := CompactPlaces.point_uniformizer hm P
  have left : e∣a := ⟨_,by simpa only [hu,mul_one] using compare u⟩
  have right : a∣e := ⟨_,by simpa only [ht,mul_one] using (compare t).symm⟩
  have eqn : a=e := le_antisymm (Int.le_of_dvd pos right)
    (Int.le_of_dvd (index_positive hm hn ι finite w) left)
  refine ⟨CompactChart.point_ext_orders ℚ M hm fun f ↦ ?_,eqn⟩
  have c := compare f
  rw [eqn] at c
  exact mul_left_cancel₀ pos.ne' c

theorem finite_fiber (x : closedPoints Cm) : ((image hm hn ι finite) ⁻¹' {x}).Finite := by
  obtain ⟨u,hu⟩ := CompactPlaces.point_uniformizer hm x
  let D := fourierPrincipal ℚ N hn (Additive.ofMul (Units.map ι.toMonoidHom u))
  apply D.support.finite_toSet.subset
  intro w hw
  have hw' : image hm hn ι finite w = x := hw
  apply Finsupp.mem_support_iff.mpr
  change fourierPrincipal ℚ N hn _ w ≠ 0
  rw [image_order,hw',hu,mul_one]
  exact (index_positive hm hn ι finite w).ne'

def pull : Weil Cm →+ Weil Cn where
  toFun D := Finsupp.ofSupportFinite (fun w ↦ index hm hn ι finite w * D (image hm hn ι finite w)) (by
    apply (D.support.finite_toSet.preimage' fun x _ ↦ finite_fiber hm hn ι finite x).subset
    intro w hw
    by_contra outside
    exact hw (mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp outside)))
  map_zero' := Finsupp.ext fun _ ↦ mul_zero _
  map_add' _ _ := Finsupp.ext fun _ ↦ mul_add _ _ _

theorem pull_principal (u : Kmˣ) :
    pull hm hn ι finite (fourierPrincipal ℚ M hm (Additive.ofMul u)) =
      fourierPrincipal ℚ N hn (Additive.ofMul (Units.map ι.toMonoidHom u)) :=
  Finsupp.ext fun w ↦ (image_order hm hn ι finite w u).symm

end OggCES.J0.CompactFieldPullback
