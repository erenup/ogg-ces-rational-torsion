import OggCES.CompactPointPullback
import OggCES.OpenPlaceSeparation

/-! Centers of discrete valuations of the modular function field
on the actual two-chart compact normalization. -/

section
noncomputable section
namespace OggCES.J0.CompactPlaces
open CompactChart CompactWeil NormalizedCharts GlobalTate IsDedekindDomain WithZero
open AlgebraicGeometry
open scoped Polynomial
set_option maxHeartbeats 500000
variable {k : Type} [Field k] [CharZero k] {N : ℕ} (hn : N≠0)
local notation "K" => field k N hn
local notation "C" => model k N hn
local notation "a₀" => parameter k N hn
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra

private theorem bounded_normalization (v : Valuation K ℤᵐ⁰) (c : ∀ q : k, v (algebraMap k K q) ≤ 1)
    (a : K) (ha : v a ≤ 1) (x : K) (hx : IsIntegral (line k a) x) : v x ≤ 1 := by
  apply DiscCenter.bounded_integral_closure (A:=line k a) v _ hx
  let S : Subalgebra k K := { v.valuationSubring.toSubring with algebraMap_mem' := c }
  have inc : line k a ≤ S := Algebra.adjoin_le (by rintro _ rfl; exact ha)
  exact fun y ↦ inc y.property

theorem bounded_chart_over (v : Valuation K ℤᵐ⁰) (c : ∀ q : k, v (algebraMap k K q) ≤ 1) :
    ∃ s : Bool, ∀ x : CompactChart.ring s k N hn, v x.val ≤ 1 := by
  by_cases h : v a₀ ≤ 1
  · refine ⟨false,fun x ↦ bounded_normalization hn v c a₀ h x.val ?_⟩
    exact (SetLike.ext_iff.mp (finiteChart_eq k N hn) _).mp x.property
  · refine ⟨true,fun x ↦ bounded_normalization hn v c a₀⁻¹ ?_ x.val x.property⟩
    rw [map_inv₀]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge h)).le

private theorem small_integer {R F : Type*} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (v : Valuation F ℤᵐ⁰) (b : ∀ x : R, v (algebraMap R F x) ≤ 1)
    {y : F} (ny : y≠0) (small : v y<1) : ∃ a : R, a≠0 ∧ v (algebraMap R F a)<1 := by
  obtain ⟨a,t,nt,e⟩ := IsFractionRing.div_surjective R y
  have tz : algebraMap R F t≠0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp nt)
  have na : a≠0 := by rintro rfl; simp [← e] at ny
  refine ⟨a,na,?_⟩
  have eqn : algebraMap R F a = y*algebraMap R F t := (div_eq_iff tz).mp e
  rw [eqn,map_mul]
  exact (mul_le_of_le_one_right zero_le (b t)).trans_lt small

/-- Every discrete valuation trivial on constants and nontrivial on the field
has an actual closed center and a strictly positive normalized order multiplier. -/
theorem exists_center_over (v : Valuation K ℤᵐ⁰) (c : ∀ q : k, v (algebraMap k K q) ≤ 1)
    {y : K} (ny : y≠0) (small : v y<1) :
    ∃ (P : closedPoints C) (e : ℤ), 0<e ∧ ∀ u : Kˣ,
      -log (v u.val)=e * fourierPrincipal k N hn (Additive.ofMul u) P := by
  obtain ⟨s, b⟩ := bounded_chart_over hn v c
  let R := CompactChart.ring s k N hn
  obtain ⟨a,na,t⟩ := small_integer (R:=R) v b ny small
  obtain ⟨p,eqv,_⟩ := OpenPlaceSeparation.exists_center_of_small (R:=R) v b na t
  obtain ⟨e,pos,orders⟩ := OpenPlaceSeparation.order_multiplier p eqv
  refine ⟨point s k N hn p,e,pos,fun u ↦ ?_⟩
  rw [principal_order]
  exact orders u.val

theorem point_uniformizer_over (P : closedPoints C) : ∃ f : Kˣ, fourierPrincipal k N hn (Additive.ofMul f) P=1 := by
  obtain ⟨s,v,rfl⟩ := cover k N hn P
  obtain ⟨t,ht⟩ := v.valuation_exists_uniformizer K
  have nz : t ≠ 0 := fun h ↦ exp_ne_zero (ht.symm.trans (h ▸ map_zero _))
  refine ⟨Units.mk0 t nz,?_⟩
  rw [principal_order]
  change -log (v.valuation K t) = 1
  rw [ht,log_exp,neg_neg]

section Rational
local instance rationalFieldAlgebra : Algebra ℚ (field ℚ N hn) := (field ℚ N hn).toSubalgebra.algebra
theorem bounded_chart (v : Valuation (field ℚ N hn) ℤᵐ⁰)
    (c : ∀ q : ℚ, v (algebraMap ℚ (field ℚ N hn) q) ≤ 1) :
    ∃ s : Bool, ∀ x : CompactChart.ring s ℚ N hn, v x.val ≤ 1 := bounded_chart_over hn v c

theorem exists_center (v : Valuation (field ℚ N hn) ℤᵐ⁰)
    (c : ∀ q : ℚ, v (algebraMap ℚ (field ℚ N hn) q) ≤ 1)
    {y : field ℚ N hn} (ny : y ≠ 0) (small : v y < 1) :
    ∃ (P : closedPoints (model ℚ N hn)) (e : ℤ), 0 < e ∧ ∀ u : (field ℚ N hn)ˣ,
      -log (v u.val) = e * fourierPrincipal ℚ N hn (Additive.ofMul u) P :=
  exists_center_over hn v c ny small

theorem point_uniformizer (P : closedPoints (model ℚ N hn)) :
    ∃ f : (field ℚ N hn)ˣ, fourierPrincipal ℚ N hn (Additive.ofMul f) P = 1 :=
  point_uniformizer_over hn P
end Rational

end OggCES.J0.CompactPlaces
