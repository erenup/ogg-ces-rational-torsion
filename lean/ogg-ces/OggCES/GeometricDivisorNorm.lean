import OggCES.CompactFixedClassPullback
import OggCES.FourierConstantAction

/-!
# Pushforward of a geometric fiber of closed points

For a map on geometric points commuting with arithmetic Galois, the image
cycle of a rational closed point descends. Its coefficient at the rational
image is determined by the ratio of the residue degrees.
-/

section
noncomputable section
namespace OggCES.J0.CompactChart

open AlgebraicGeometry NormalizedCharts GlobalTate CompactWeil FourierGalois CompactGalois
set_option maxHeartbeats 650000

variable {M N : ℕ} (hm : M ≠ 0) (hn : N ≠ 0)
local notation "Yₘ" => model Constants M hm
local notation "Yₙ" => model Constants N hn
local notation "Xₘ" => model ℚ M hm
local notation "Xₙ" => model ℚ N hn
attribute [local instance] fieldAlgebra pointAction divisorAction

private theorem degree_single_point {k : Type} [Field k] [CharZero k] {a : ℕ} (ha : a ≠ 0)
    (x : closedPoints (model k a ha)) (w : ℤ) :
    degree (modelToConstants k a ha) (Finsupp.single x w) =
      w * residueDegree (modelToConstants k a ha) x.val := by
  simp [degree, Finsupp.weight_apply]

variable (f : closedPoints (model Constants N hn) → closedPoints (model Constants M hm))
  (F : closedPoints (model ℚ N hn) → closedPoints (model ℚ M hm))

theorem degree_map_geometric (D : Weil Yₙ) :
    degree (modelToConstants Constants M hm) (Finsupp.mapDomain f D) =
      degree (modelToConstants Constants N hn) D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp [Finsupp.mapDomain_add, hD, hE]
  | single x w => simp [degree_single_point, geometric_degree_one]

/-- Pushforward commutes with scalar extension on a single point with the
indicated residue-field multiplicity. -/
theorem map_geometric_fiber (square : ∀ y, closedProjection Constants M hm (f y) = F (closedProjection Constants N hn y))
    (equivariance : ∀ (σ : Gal(Constants/ℚ)) y,
      f (liftConstant N hn σ • y) = liftConstant M hm σ • f y)
    (x : closedPoints Xₙ) (r : ℕ)
    (residue : residueDegree (modelToConstants ℚ M hm) (F x).val * r =
      residueDegree (modelToConstants ℚ N hn) x.val) (w : ℤ) :
    Finsupp.mapDomain f (pullback Constants N hn (Finsupp.single x w)) =
      pullback Constants M hm (Finsupp.single (F x) (w * r)) := by
  classical
  let D := pullback Constants N hn (Finsupp.single x w)
  have fixed (τ : Gal(field Constants M hm / field ℚ M hm)) :
      τ • Finsupp.mapDomain f D = Finsupp.mapDomain f D := by
    obtain ⟨σ, rfl⟩ := (constantGroupEquiv M hm).surjective τ
    let s := liftConstant N hn σ
    let t := liftConstant M hm σ
    have h : s • D = D := pullback_fixed N hn _ _
    change Finsupp.equivMapDomain (MulAction.toPerm t) (Finsupp.mapDomain f D) = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have comp : (MulAction.toPerm t) ∘ f = f ∘ (MulAction.toPerm s) :=
      funext fun y ↦ (equivariance σ y).symm
    rw [comp, Finsupp.mapDomain_comp, ← Finsupp.equivMapDomain_eq_mapDomain]
    exact congrArg (Finsupp.mapDomain f) h
  obtain ⟨d, hd⟩ := exists_divisor_pullback M hm _ fixed
  have at_one : d = Finsupp.single (F x) (d (F x)) := by
    ext y
    by_cases h : y = F x
    · simp [h]
    · rw [Finsupp.single_eq_of_ne h]
      obtain ⟨z, rfl⟩ := closedProjection_surjective Constants M hm y
      rw [← pullback_apply, hd]
      rw [← Finsupp.notMem_support_iff]
      intro hmem
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
      have hx : closedProjection Constants N hn v = x := by
        by_contra ne
        have vx : D v ≠ 0 := Finsupp.mem_support_iff.mp hv
        change (Finsupp.single x w) (closedProjection Constants N hn v) ≠ 0 at vx
        exact vx (Finsupp.single_eq_of_ne ne)
      exact h ((square v).trans (congrArg F hx))
  have deg := (degree_pullback M hm d).symm.trans
    ((congrArg (degree (modelToConstants Constants M hm)) hd).trans
      ((degree_map_geometric hm hn f D).trans (degree_pullback N hn _)))
  conv_lhs at deg => rw [at_one, degree_single_point]
  rw [degree_single_point] at deg
  have weight : d (F x) = w * r := by
    let : IsProper (modelToConstants ℚ M hm) := BinaryProj.model_proper ℚ M hm
    have pos := residueDegree_positive ℚ (modelToConstants ℚ M hm) (F x)
    apply mul_right_cancel₀ (by exact_mod_cast pos.ne' : (residueDegree (modelToConstants ℚ M hm) (F x).val : ℤ) ≠ 0)
    rw [deg, ← residue, Nat.cast_mul]
    ring
  rw [← hd, ← weight, ← at_one]

end OggCES.J0.CompactChart
