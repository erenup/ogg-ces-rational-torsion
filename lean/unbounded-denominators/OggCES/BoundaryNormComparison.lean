module
public import OggCES.BoundaryDegree
public import OggCES.ReciprocalWeilOrders
public import OggCES.NormFiberDegree

/-! Agreement of divisor restriction at infinity with divisor pushforward
to the origin of the reciprocal affine line. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry IsDedekindDomain NormalizedCharts GlobalTate
open scoped Polynomial RatFunc
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "S" => reciprocalChart k N hn
local notation "C" => model k N hn
local notation "z" => normalizedCoordinate k (parameter k N hn)⁻¹
local instance : Algebra k K := (field k N hn).toSubalgebra.algebra
local instance : IsDedekindDomain S := chart_dedekind k N hn _ fun h ↦ parameter_transcendental k N hn (IsAlgebraic.inv_iff.mp h)
attribute [local instance] reciprocal_fraction_all

variable [Algebra k[X] (reciprocalChart k N hn)] [Module.Finite k[X] (reciprocalChart k N hn)]
  [IsScalarTower k k[X] (reciprocalChart k N hn)]
  (hX : algebraMap k[X] (reciprocalChart k N hn) Polynomial.X =
    normalizedCoordinate k (parameter k N hn)⁻¹)

include hX

omit [IsScalarTower k k[X] (reciprocalChart k N hn)] in
theorem under_origin_iff (w : HeightOneSpectrum S) :
    z ∈ w.asIdeal ↔ w.under k[X] = ReciprocalRatFunc.origin k := by
  have h : Polynomial.X ∈ (w.under k[X]).asIdeal ↔ z ∈ w.asIdeal := by
    change algebraMap k[X] S Polynomial.X ∈ w.asIdeal ↔ _
    rw [hX]
    rfl
  refine ⟨fun hw ↦ ReciprocalRatFunc.eq_origin_of_X_mem k _ (h.mpr hw),fun e ↦ h.mp ?_⟩
  rw [e]
  exact Ideal.subset_span (Set.mem_singleton Polynomial.X)

theorem boundary_degree_eq_push (u : Additive (C).functionFieldˣ) :
    let x := modelFunctionField k N hn u.toMul.val
    let hx : x ≠ 0 := by simp [x]
    affineDegree k S (boundaryDivisor k N hn (principal k N hn u)) =
      NormPushforward.pushDivisor k[X] S (NormPushforward.principal (R := S) x hx)
        (ReciprocalRatFunc.origin k) := by
  classical
  let x := modelFunctionField k N hn u.toMul.val
  have hx : x ≠ 0 := by simp [x]
  let D := NormPushforward.principal (R := S) x hx
  let v := ReciprocalRatFunc.origin k
  have e : boundaryDivisor k N hn (principal k N hn u) = D.filter fun w ↦ w.under k[X] = v := by
    ext w
    change ((inverseRestrict k N hn (principal k N hn u)).filter fun t ↦ z ∈ t.asIdeal) w =
      (D.filter fun t ↦ t.under k[X] = v) w
    rw [Finsupp.filter_apply,Finsupp.filter_apply,under_origin_iff k N hn hX w]
    by_cases h : w.under k[X] = v
    · change w.under k[X] = ReciprocalRatFunc.origin k at h
      simp only [v,h,ite_true]
      exact reciprocal_principal k N hn u w
    · change w.under k[X] ≠ ReciprocalRatFunc.origin k at h
      simp only [v,h,ite_false]
  change affineDegree k S _ = NormPushforward.pushDivisor k[X] S D v
  rw [e,fiber_degree k k[X] S v D,ReciprocalRatFunc.origin_degree,Nat.cast_one,mul_one]

end OggCES.J0.CompactWeil
