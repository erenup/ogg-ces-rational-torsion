import OggCES.GeometricDivisorNorm
import OggCES.UpstreamHeckeBaseChange
import OggCES.UpstreamJacobianGalois
import OggCES.UpstreamCompactNorm

/-!
# The geometric norm of a rational divisor

Extension to the algebraic closure splits a rational closed point into
its orbit. The inertia degree in the rational norm is the multiplicity
with which this orbit maps onto the orbit of the image point.
-/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactWeil CompactChart NormalizedCharts
  GlobalTate FourierGalois CompactGalois
open scoped Pointwise
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem restrict_semilinear {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral)
    (s : SemilinearAut k K) (t : SemilinearAut k L) (h : ∀ x, φ (s • x) = t • φ x)
    (v : Place k L) : (t • v).restrictAlong φ hφ = s • v.restrictAlong φ hφ := by
  apply Place.ext
  apply SetLike.ext
  intro x
  have restrict_mem (w : Place k L) (a : K) :
      a ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ φ a ∈ w.toValuationSubring := Iff.rfl
  rw [restrict_mem, SemilinearAut.smul_toValuationSubring, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, restrict_mem]
  have eqn := congrArg (fun a : L ↦ t⁻¹ • a) (h (s⁻¹ • x))
  rw [smul_inv_smul, inv_smul_smul] at eqn
  rw [eqn]

local instance (k : Type) [Field k] [CharZero k] (a : ℕ) (ha : a ≠ 0) :
    Field (field k a ha) := (field k a ha).toField
local instance (priority := 999999) (k : Type) [Field k] [CharZero k] (a : ℕ) (ha : a ≠ 0) :
    Algebra k (field k a ha) := (field k a ha).toSubalgebra.algebra
attribute [local instance] CompactChart.fieldAlgebra pointAction
variable {M N : ℕ} [NeZero M] [NeZero N]
local notation "hm" => NeZero.ne M
local notation "hn" => NeZero.ne N
local notation "Em" => field Constants M hm
local notation "En" => field Constants N hn
local notation "Km" => field ℚ M hm
local notation "Kn" => field ℚ N hn

def restrictedPoint {k : Type} [Field k] [CharZero k]
    (φ : field k M hm →ₐ[k] field k N hn) (hφ : φ.toRingHom.IsIntegral)
    (y : closedPoints (model k N hn)) : closedPoints (model k M hm) :=
  center hm (((placeEquiv hn).symm y).restrictAlong φ hφ)

theorem restrictedPoint_center {k : Type} [Field k] [CharZero k]
    (φ : field k M hm →ₐ[k] field k N hn) (hφ : φ.toRingHom.IsIntegral) (v : Place k (field k N hn)) :
    restrictedPoint φ hφ (center hn v) = center hm (v.restrictAlong φ hφ) := by
  change center hm ((((placeEquiv hn).symm ((placeEquiv hn) v))).restrictAlong φ hφ) = _
  rw [Equiv.symm_apply_apply]

private theorem restrict_degree {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral) (v : Place k L) :
    (v.restrictAlong φ hφ).deg * v.inertiaDegAlong φ hφ = v.deg := by
  let := algebraAlong φ
  have := isScalarTower_along φ
  have := isIntegral_along φ hφ
  exact v.deg_restrict_mul_inertiaDeg (F := K)

theorem geometric_norm_map (φ : Em →ₐ[Constants] En) (hφ : φ.toRingHom.IsIntegral)
    (D : Divisor Constants En) :
    divisorEquiv hm (Divisor.pushforwardAlong φ hφ D) =
      Finsupp.mapDomain (restrictedPoint φ hφ) (divisorEquiv hn D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [Finsupp.mapDomain_add,hD,hE]
  | single v w =>
    have d := restrict_degree φ hφ v
    rw [place_degree hm, place_degree hn, geometric_degree_one, geometric_degree_one, one_mul] at d
    rw [Divisor.pushforwardAlong_single, d, Nat.cast_one, mul_one]
    change Finsupp.equivMapDomain (placeEquiv hm) _ =
      Finsupp.mapDomain _ (Finsupp.equivMapDomain (placeEquiv hn) _)
    rw [Finsupp.equivMapDomain_single, Finsupp.equivMapDomain_single, Finsupp.mapDomain_single]
    exact congrArg (fun x ↦ Finsupp.single x w) (restrictedPoint_center φ hφ v).symm

theorem restrictedPoint_galois (φ : Em →ₐ[Constants] En) (hφ : φ.toRingHom.IsIntegral)
    (σ : Gal(Constants/ℚ)) (h : ∀ x : Em, φ (liftConstant M hm σ x) = liftConstant N hn σ (φ x))
    (y : closedPoints (model Constants N hn)) :
    restrictedPoint φ hφ (liftConstant N hn σ • y) = liftConstant M hm σ • restrictedPoint φ hφ y := by
  obtain ⟨v, rfl⟩ := center_surjective hn y
  change restrictedPoint φ hφ (conjugate N hn (liftConstant N hn σ) (center hn v)) =
    conjugate M hm (liftConstant M hm σ) (restrictedPoint φ hφ (center hn v))
  rw [← center_galois, restrictedPoint_center, restrictedPoint_center, ← center_galois]
  exact congrArg (center hm) (restrict_semilinear φ hφ (coefficientSemilinear M σ)
    (coefficientSemilinear N σ) h v)

/-- The norm on geometric places agrees on rational cycles with the compact
norm weighted by the actual residue extension degree. -/
theorem norm_constant_extension (i : Km →ₐ[ℚ] Kn) (hi : i.toRingHom.Finite)
    (φ : Em →ₐ[Constants] En) (hφ : φ.toRingHom.IsIntegral)
    (sq : ∀ x : Km, φ (rationalInclusion Constants M hm x) = rationalInclusion Constants N hn (i x))
    (coeff : ∀ (σ : Gal(Constants/ℚ)) (x : Em), φ (liftConstant M hm σ x) = liftConstant N hn σ (φ x))
    (rat : ∀ v : Place ℚ Kn, CompactFieldPullback.image hm hn i.toRingHom hi (center hn v) =
      center hm (v.restrictAlong i hi.to_isIntegral))
    (D : Weil (model ℚ N hn)) :
    divisorEquiv hm (Divisor.pushforwardAlong φ hφ ((divisorEquiv hn).symm (pullback Constants N hn D))) =
      pullback Constants M hm (normWeil hm hn i hi.to_isIntegral D) := by
  rw [geometric_norm_map, AddEquiv.apply_symm_apply]
  have square (y : closedPoints (model Constants N hn)) :
      closedProjection Constants M hm (restrictedPoint φ hφ y) =
        restrictedPoint i hi.to_isIntegral (closedProjection Constants N hn y) := by
    obtain ⟨v, rfl⟩ := center_surjective hn y
    rw [restrictedPoint_center]
    have s := (restricted_center_index hm hn i.toRingHom hi φ hφ sq v).1
    rw [← s]
    obtain ⟨w, hw⟩ := center_surjective (k := ℚ) hn (closedProjection Constants N hn (center hn v))
    rw [← hw, rat, restrictedPoint_center]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [Finsupp.mapDomain_add,hD,hE]
  | single x w =>
    obtain ⟨v, rfl⟩ := center_surjective (k := ℚ) hn x
    rw [normWeil_single]
    have deg := restrict_degree i hi.to_isIntegral v
    rw [place_degree hm, place_degree hn] at deg
    have h := map_geometric_fiber hm hn (restrictedPoint φ hφ) (restrictedPoint i hi.to_isIntegral)
      square (fun σ ↦ restrictedPoint_galois φ hφ σ (coeff σ)) (center hn v) (v.inertiaDegAlong i hi.to_isIntegral)
      (by rw [restrictedPoint_center]; exact deg) w
    rwa [restrictedPoint_center] at h

end OggCES.J0.UpstreamModular
