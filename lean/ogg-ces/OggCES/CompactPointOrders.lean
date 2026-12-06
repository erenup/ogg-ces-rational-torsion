import OggCES.CompactPointPullback

/-! Intrinsic orders of rational functions distinguish closed points of
the compact normalization, including points on different affine charts. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry IsDedekindDomain NormalizedCharts GlobalTate CompactWeil WithZero
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N≠0)
local notation "F" => field k N hn
local notation "C" => model k N hn
local notation "a" => parameter k N hn
local instance : Algebra k F := (field k N hn).toSubalgebra.algebra

def parameterUnit : Fˣ := Units.mk0 a (parameter_ne_zero k N hn)

theorem finite_iff_order (x : closedPoints C) :
    x.val∈Set.range (affineOpen k N hn) ↔
      0 ≤ fourierPrincipal k N hn (Additive.ofMul (parameterUnit k N hn)) x := by
  constructor
  · intro hx
    obtain ⟨v,rfl⟩ := (in_finite_chart_iff k N hn x).mpr hx
    rw [fourierPrincipal_finite]
    let b : affineRing k N hn := ⟨a,isIntegral_algebraMap (R:=k[X]) (A:=F) (x:=Polynomial.X)⟩
    have w := v.valuation_le_one (K:=F) b
    have nz := (map_ne_zero (v.valuation F)).mpr (parameter_ne_zero k N hn)
    change v.valuation F a ≤ 1 at w
    change 0 ≤ - log (v.valuation F a)
    have le : log (v.valuation F a) ≤ 0 := exp_le_exp.mp (by rwa [exp_log nz,exp_zero])
    omega
  · contrapose!
    intro hx
    obtain ⟨v,rfl⟩ := exists_inversePoint k N hn x hx
    rw [fourierPrincipal_inverse]
    let : IsDedekindDomain (reciprocalChart k N hn) := dedekind true k N hn
    let : IsFractionRing (reciprocalChart k N hn) F := fraction true k N hn
    have mem := (boundary_iff k N hn v).mp hx
    have lt := (v.valuation_lt_one_iff_mem (K:=F) _).mpr mem
    change v.valuation F a⁻¹ < 1 at lt
    rw [map_inv₀,inv_lt_one₀ (by exact lt_of_le_of_ne zero_le ((map_ne_zero _).mpr (parameter_ne_zero k N hn)).symm)] at lt
    have nz := (map_ne_zero (v.valuation F)).mpr (parameter_ne_zero k N hn)
    have pos : 0 < log (v.valuation F a) := exp_lt_exp.mp (by rwa [exp_log nz,exp_zero])
    change - log (v.valuation F a) < 0
    omega

theorem point_eq_of_order {s : Bool} {p q : HeightOneSpectrum (ring s k N hn)}
    (h : ∀ u : Fˣ, fourierPrincipal k N hn (Additive.ofMul u) (point s k N hn p) =
      fourierPrincipal k N hn (Additive.ofMul u) (point s k N hn q)) : p=q := by
  have same (f : F) : p.valuation F f=q.valuation F f := by
    by_cases hf : f=0
    · simp [hf]
    let u := Units.mk0 f hf
    have eq := h u
    rw [principal_order,principal_order,neg_inj] at eq
    change log (p.valuation F f)=log (q.valuation F f) at eq
    simpa only [exp_log ((map_ne_zero (p.valuation F)).mpr hf),
      exp_log ((map_ne_zero (q.valuation F)).mpr hf)] using congrArg exp eq
  apply HeightOneSpectrum.ext
  ext v
  rw [← p.valuation_lt_one_iff_mem (K:=F),← q.valuation_lt_one_iff_mem (K:=F),same]

theorem point_ext_orders {x y : closedPoints C} (h : ∀ u : Fˣ,
    fourierPrincipal k N hn (Additive.ofMul u) x = fourierPrincipal k N hn (Additive.ofMul u) y) : x=y := by
  have same : x.val∈Set.range (affineOpen k N hn) ↔ y.val∈Set.range (affineOpen k N hn) := by
    rw [finite_iff_order,finite_iff_order,h]
  by_cases hx : x.val∈Set.range (affineOpen k N hn)
  · obtain ⟨v,rfl⟩ := (in_finite_chart_iff k N hn x).mpr hx
    obtain ⟨w,rfl⟩ := (in_finite_chart_iff k N hn y).mpr (same.mp hx)
    exact congrArg (point false k N hn) (point_eq_of_order k N hn (s:=false) h)
  · obtain ⟨v,rfl⟩ := exists_inversePoint k N hn x hx
    obtain ⟨w,rfl⟩ := exists_inversePoint k N hn y (hx ∘ same.mpr)
    exact congrArg (point true k N hn) (point_eq_of_order k N hn (s:=true) h)

end OggCES.J0.CompactChart
