import OggCES.GammaOneHeckeInfinity
import OggCES.GammaOneGeometricHeckeBranches
import Theorems.Thm_ModularCurve_finiteAlong_laurentBaseChange_qExpFunctionFieldC
import Definitions.Def_ModularCurve_X1DegeneracyPullback

/-! # The order of the Hecke transform of j at every cusp -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal OggCES.J1.Fourier
open scoped MatrixGroups
local notation "C" => AlgebraicClosure ℚ

/-- The geometric j-line has a unique pole of its modular coordinate. -/
theorem level_one_cusp_eq_infinity (w : GeometricPlace 1) (pole : w.ord (geometricJ 1) < 0) :
    w = infinityPlace 1 := by
  let Γ := Gamma1 1
  let H := Subgroup.zpowers ModularGroup.T ⊔ Subgroup.zpowers (-1 : SL(2,ℤ))
  have mem (g : SL(2,ℤ)) : g ∈ Γ :=
    (Gamma1_mem 1 g).mpr ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  let : Subsingleton (DoubleCoset.Quotient (Γ : Set SL(2,ℤ)) H) := ⟨fun x y ↦ by
    rw [← DoubleCoset.out_eq' Γ H x,← DoubleCoset.out_eq' Γ H y]
    exact (DoubleCoset.eq Γ H _ _).mpr ⟨y.out*x.out⁻¹,mem _,1,H.one_mem,by group⟩⟩
  have card := natCard_place_ord_neg_laurentBaseChange_gamma1_eq_natCard_doubleCoset C 1 (geometricJ 1) rfl
  have one : Nat.card (DoubleCoset.Quotient (Γ : Set SL(2,ℤ)) H) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  let P := {v : GeometricPlace 1 // v.ord (geometricJ 1) < 0}
  let : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (card.trans one)).1
  exact congrArg Subtype.val (Subsingleton.elim (α := P) ⟨w,pole⟩ ⟨infinityPlace 1,infinity_pole 1⟩)

variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "ι" => rationalFunctionHom (x1FunctionField N)

/-- Every lower-right diamond operator fixes the rational modular coordinate. -/
theorem diamond_rationalCoordinate (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) :
    Diamond.pullback N d (rationalCoordinate N) = rationalCoordinate N := by
  apply (rationalFunctionHom (x1FunctionField N)).injective
  apply (SemilinearAut.toRingAut (Diamond.pointAction N d)).injective
  change Diamond.pointAction N d • (rationalFunctionHom (x1FunctionField N) (Diamond.pullback N d (rationalCoordinate N))) =
    Diamond.pointAction N d • (rationalFunctionHom (x1FunctionField N) (rationalCoordinate N))
  rw [Diamond.pointAction_pullback,rationalCoordinate_geometric,Diamond.pointAction_j]

/-- The transform of j is obtained from the same rational function at level one. -/
theorem onFunctions_coordinate_from_one (good : r.Coprime N) :
    onFunctions good (rationalCoordinate N) =
      IntermediateField.inclusion (x1FunctionFieldC_le_of_dvd ℚ (one_dvd N))
        (onFunctions (Nat.coprime_one_right r) (rationalCoordinate 1)) := by
  apply (towerEmbedding N).injective
  apply Subtype.ext
  rw [towerEmbedding_of_level_dvd (one_dvd N),tower_onFunctions,tower_onFunctions,
    diamond_rationalCoordinate,diamond_rationalCoordinate,towerEmbedding_rationalCoordinate,towerEmbedding_rationalCoordinate]

private theorem rational_val (A : IntermediateField ℚ (LaurentSeries ℚ)) (x : A) :
    (rationalFunctionHom A x).val = coeffEmb C x.val := rfl

omit [NeZero N] in
private theorem baseChange_from_one (x : x1FunctionField 1) :
    ι (IntermediateField.inclusion (x1FunctionFieldC_le_of_dvd ℚ (one_dvd N)) x) =
      x1LevelInclBar C (one_dvd N) (rationalFunctionHom (x1FunctionField 1) x) := by
  apply Subtype.ext
  let inc := x1FunctionFieldC_le_of_dvd ℚ (one_dvd N)
  calc
    (ι (IntermediateField.inclusion inc x)).val = coeffEmb C (IntermediateField.inclusion inc x).val := rational_val _ _
    _ = coeffEmb C x.val := congrArg (coeffEmb C) (IntermediateField.coe_inclusion inc x)
    _ = (rationalFunctionHom (x1FunctionField 1) x).val := (rational_val _ x).symm
    _ = _ := (coe_x1LevelInclBar C (one_dvd N) (rationalFunctionHom (x1FunctionField 1) x)).symm

/-- Pullback from the j-line multiplies orders by the pole width. -/
theorem pull_from_one_cusp_order (v : GeometricPlace N) (pole : v.ord (geometricJ N) < 0)
    (x : x1FunctionFieldBar 1) : v.ord (x1LevelInclBar C (one_dvd N) x) =
      (-v.ord (geometricJ N))*(infinityPlace 1).ord x := by
  let φ := x1LevelInclBar C (one_dvd N)
  have Tmem (m : ℕ) : ModularGroup.T ∈ Gamma1 m := by rw [Gamma1_mem]; simp [ModularGroup.T]
  have finite : FiniteAlong C φ := finiteAlong_laurentBaseChange_qExpFunctionFieldC C (Tmem 1) (Tmem N) φ
  have integ : φ.toRingHom.IsIntegral := by
    let := algebraAlong φ
    let : Module.Finite ↥(x1FunctionFieldBar 1) ↥(x1FunctionFieldBar N) := finite
    exact fun y ↦ IsIntegral.of_finite _ y
  let w := v.restrictAlong φ integ
  let e : ℤ := v.ramificationIndexAlong φ
  have j : φ (geometricJ 1) = geometricJ N := Subtype.ext (coe_x1LevelInclBar C (one_dvd N) (geometricJ 1))
  have ordj : v.ord (geometricJ N) = e*w.ord (geometricJ 1) :=
    (congrArg v.ord j).symm.trans (v.ord_restrictAlong φ integ (geometricJ 1))
  have ew : w = infinityPlace 1 := level_one_cusp_eq_infinity w (by
    by_contra! h
    exact pole.not_ge (ordj ▸ mul_nonneg (Int.natCast_nonneg _) h))
  rw [ew,infinity_order_j,mul_neg_one] at ordj
  calc
    _ = e*w.ord x := v.ord_restrictAlong φ integ x
    _ = _ := by rw [ew,ordj,neg_neg]

private theorem coordinate_infinity_order (q : ℕ) [Fact q.Prime] :
    (infinityPlace 1).ord (rationalFunctionHom (x1FunctionField 1)
      (onFunctions (Nat.coprime_one_right q) (rationalCoordinate 1))) = -((q:ℤ)+1) := by
  let j := rationalCoordinate 1
  have nz : j ≠ 0 := by
    intro z
    exact geometricJ_ne_zero 1 ((rationalCoordinate_geometric 1).symm.trans (by
      change rationalFunctionHom (x1FunctionField 1) j = 0
      rw [z,map_zero]))
  let u := Units.mk0 j nz
  let ρ := rationalFunctionHom (x1FunctionField 1)
  let v := infinityPlace 1
  have ord : v.ord (ρ j) = -1 := (congrArg v.ord (rationalCoordinate_geometric 1)).trans (infinity_order_j 1)
  let d := ZMod.unitOfCoprime q (Nat.coprime_one_right q)
  have ord' : v.ord (ρ (Diamond.pullback 1 d j)) = -1 :=
    (congrArg (fun y ↦ v.ord (ρ y)) (diamond_rationalCoordinate 1 d)).trans ord
  have h := infinity_order_onFunctions (Nat.coprime_one_right q) u
  change v.ord (ρ (onFunctions (Nat.coprime_one_right q) j)) = v.ord (ρ j) + (q:ℤ)*v.ord (ρ (Diamond.pullback 1 d j)) at h
  exact h.trans (by rw [ord,ord']; ring)

/-- At every cusp, Tᵣj has (r+1) times the pole order of j. -/
theorem onFunctions_coordinate_cusp_order (good : r.Coprime N) (v : GeometricPlace N)
    (pole : v.ord (geometricJ N) < 0) :
    v.ord (ι (onFunctions good (rationalCoordinate N))) = ((r:ℤ)+1)*v.ord (geometricJ N) := by
  rw [onFunctions_coordinate_from_one,baseChange_from_one,pull_from_one_cusp_order v pole,coordinate_infinity_order r]
  ring

end OggCES.J1.GoodHecke

