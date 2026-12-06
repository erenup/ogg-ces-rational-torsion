import OggCES.CompactRationalPrincipal

/-! Pullback on actual closed points and classes for the structural base
change to the algebraic closure of the rational numbers. -/

section
noncomputable section
namespace OggCES.J0.CompactChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate PlaneNormalization FourierGalois CompactWeil IsDedekindDomain
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (s : Bool) (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "Aₛ" => ring s k N hn
local notation "Bₛ" => ring s ℚ N hn
local notation "F" => field k N hn
local notation "C" => model ℚ N hn

def chart : Spec (.of Aₛ) ⟶ model k N hn := by
  cases s
  · exact affineOpen k N hn
  · exact inverseOpen k N hn

theorem point_chart (v : HeightOneSpectrum Aₛ) :
    (point s k N hn v).val = chart s k N hn (⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum Aₛ) := by cases s <;> rfl

theorem natural_chart : chart s k N hn ≫ modelToRational k N hn =
    Spec.map (CommRingCat.ofHom (algebraMap Bₛ Aₛ)) ≫ chart s ℚ N hn := by
  cases s
  · change (_ ≫ colimit.ι _ WalkingSpan.left) ≫ colimMap (changeDiagram k N hn) =
      _ ≫ _ ≫ colimit.ι _ WalkingSpan.left
    rw [Category.assoc,ι_colimMap,← Category.assoc,← Category.assoc]
    congr 1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    erw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    apply Subtype.ext
    change chartMap k N hn (firstChart ℚ N hn) ((1 : k) ⊗ₜ[ℚ] (b : firstChart ℚ N hn)) = _
    rw [chartMap_pure,map_one,one_mul]
    exact (inclusion_field false k N hn ((finiteChartEquiv ℚ N hn).symm b)).symm
  · change colimit.ι _ WalkingSpan.right ≫ colimMap (changeDiagram k N hn) =
      _ ≫ colimit.ι _ WalkingSpan.right
    rw [ι_colimMap]
    rfl

theorem point_above (v : HeightOneSpectrum Bₛ) (w : HeightOneSpectrum Aₛ)
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    modelToRational k N hn (point s k N hn w).val = (point s ℚ N hn v).val := by
  rw [point_chart,point_chart,← Scheme.Hom.comp_apply,natural_chart,Scheme.Hom.comp_apply]
  apply congrArg (chart s ℚ N hn)
  apply PrimeSpectrum.ext
  exact hw.over.symm

section Algebraic
variable [Algebra.IsIntegral ℚ k]

private theorem lies_below (w : HeightOneSpectrum Aₛ) :
    ∃ v : HeightOneSpectrum Bₛ, w.asIdeal.LiesOver v.asIdeal := by
  let : Module Bₛ Aₛ := (baseAlgebra s k N hn).toModule
  let : Module.IsTorsionFree Bₛ Aₛ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (TensorChartPlaces.inclusion_injective k Bₛ Aₛ (scalar s k N hn))
  exact ⟨w.under Bₛ,⟨rfl⟩⟩

/-- The actual morphism between compact schemes carries every geometric
closed point to a rational closed point. -/
def closedProjection (x : closedPoints (model k N hn)) : closedPoints C :=
  ⟨modelToRational k N hn x.val,by
    obtain ⟨t,w,rfl⟩ := cover k N hn x
    obtain ⟨v,hv⟩ := lies_below t k N hn w
    rw [point_above t k N hn v w hv]
    exact (point t ℚ N hn v).property⟩

theorem closedProjection_point (v : HeightOneSpectrum Bₛ) (w : HeightOneSpectrum Aₛ) (hw : w.asIdeal.LiesOver v.asIdeal) :
    closedProjection k N hn (point s k N hn w) = point s ℚ N hn v := Subtype.ext (point_above s k N hn v w hw)

omit [Algebra.IsIntegral ℚ k] in
theorem finite_chart_fiber (v : HeightOneSpectrum Bₛ) :
    {w : HeightOneSpectrum Aₛ | w.asIdeal.LiesOver v.asIdeal}.Finite := by
  obtain ⟨r,hr,nr⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let b := algebraMap Bₛ Aₛ r
  have nb : b ≠ 0 := by
    intro h
    exact nr (TensorChartPlaces.inclusion_injective k Bₛ Aₛ (scalar s k N hn)
      (h.trans (map_zero (algebraMap Bₛ Aₛ)).symm))
  apply (Ideal.finite_factors (I := Ideal.span {b}) (by simpa [Ideal.span_singleton_eq_bot] using nb)).subset
  intro w hw
  have mem : b ∈ w.asIdeal := by
    change r ∈ w.asIdeal.under Bₛ
    rw [← (show w.asIdeal.LiesOver v.asIdeal from hw).over]
    exact hr
  exact w.asIdeal.dvd_span_singleton.mpr mem

omit [Algebra.IsIntegral ℚ k] in
theorem point_injective : Function.Injective (point s k N hn) := by
  cases s
  · exact (finitePoint k N hn).injective
  · exact (inversePoint k N hn).injective

private theorem chart_preimage (x : closedPoints C) :
    {w : HeightOneSpectrum Aₛ | closedProjection k N hn (point s k N hn w) = x}.Finite := by
  classical
  by_cases h : x ∈ Set.range (point s ℚ N hn)
  · obtain ⟨v,rfl⟩ := h
    apply (finite_chart_fiber s k N hn v).subset
    intro w e
    obtain ⟨u,hu⟩ := lies_below s k N hn w
    have h' : point s ℚ N hn u = point s ℚ N hn v := (closedProjection_point s k N hn u w hu).symm.trans e
    exact point_injective s ℚ N hn h' ▸ hu
  · apply (Set.finite_empty (α := HeightOneSpectrum Aₛ)).subset
    intro w e
    obtain ⟨u,hu⟩ := lies_below s k N hn w
    exact h ⟨u,(closedProjection_point s k N hn u w hu).symm.trans e⟩

theorem finite_closed_fiber (x : closedPoints C) :
    {y : closedPoints (model k N hn) | closedProjection k N hn y = x}.Finite := by
  apply ((chart_preimage false k N hn x).image (point false k N hn) |>.union
    ((chart_preimage true k N hn x).image (point true k N hn))).subset
  intro y h
  obtain ⟨t,w,rfl⟩ := cover k N hn y
  cases t
  · exact Or.inl ⟨w,h,rfl⟩
  · exact Or.inr ⟨w,h,rfl⟩

/-- Pullback of Weil divisors by extension of constants. The multiplicity
of every component is one and each closed fiber is finite. -/
def pullback : Weil C →+ Weil (model k N hn) where
  toFun d := Finsupp.ofSupportFinite (fun y ↦ d (closedProjection k N hn y)) (by
    classical
    apply (d.support.finite_toSet.biUnion fun x _ ↦ finite_closed_fiber k N hn x).subset
    intro y hy
    exact Set.mem_iUnion₂.mpr ⟨_,Finsupp.mem_support_iff.mpr hy,rfl⟩)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] theorem pullback_apply (d : Weil C) (y : closedPoints (model k N hn)) :
    pullback k N hn d y = d (closedProjection k N hn y) := rfl

theorem closedProjection_surjective : Function.Surjective (closedProjection k N hn) := by
  intro x
  obtain ⟨t,v,rfl⟩ := cover ℚ N hn x
  obtain ⟨w,hw⟩ := exists_above t k N hn v
  exact ⟨_,closedProjection_point t k N hn v w hw⟩

theorem pullback_injective : Function.Injective (pullback k N hn) := by
  intro d e h
  ext x
  obtain ⟨y,rfl⟩ := closedProjection_surjective k N hn x
  exact DFunLike.congr_fun h y

end Algebraic

theorem extends_pullback (d : Weil C) :
    Extends N hn d (pullback Constants N hn d) := by
  intro t v w hw
  rw [pullback_apply,closedProjection_point t Constants N hn v w hw]

theorem extends_iff_pullback_eq (d : Weil C) (D : Weil (model Constants N hn)) :
    Extends N hn d D ↔ pullback Constants N hn d = D := by
  refine ⟨fun h ↦ ?_,fun e ↦ e ▸ extends_pullback N hn d⟩
  ext x
  obtain ⟨t,w,rfl⟩ := cover Constants N hn x
  obtain ⟨v,hw⟩ := lies_below t Constants N hn w
  exact ((extends_pullback N hn d) t v w hw).trans (h t v w hw).symm

end OggCES.J0.CompactChart
