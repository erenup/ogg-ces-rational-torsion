import OggCES.ModularGeometricFieldCompatibility
import OggCES.DyadicModularLineCover

/-! # Geometric orders of the radicand produced by the dyadic line cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open OggCES.GenericFibre OggCES.DyadicPicard OggCES.DyadicCover

namespace AlgebraicCurve.CurveModel
variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- A unit on an open neighbourhood of a closed point has order zero at
the place assigned to that point by the curve model. -/
theorem ord_genericUnit_of_mem (M : CurveModel k E) (x : closedPoints M.C) {U : M.C.Opens}
    (hx : x.val ∈ U) (η : genericPoint M.C ∈ U) (u : (Γ(M.C,U))ˣ) :
    (M.placeOfPoint x).ord (M.ffEquiv.symm (genericUnit η u).val) = 0 := by
  let v := M.placeOfPoint x
  let f := M.ffEquiv.symm.toRingHom.comp (M.C.presheaf.germ U (genericPoint M.C) η).hom
  have reg (b : Γ(M.C,U)) : f b ∈ v.toValuationSubring.toSubring := by
    rw [show v.toValuationSubring.toSubring = _ from (M.range_stalk_eq x).symm]
    refine ⟨(M.C.presheaf.germ U x.val hx).hom b,?_⟩
    change M.ffEquiv.symm ((M.C.presheaf.germ U x.val hx ≫
      M.C.presheaf.stalkSpecializes (genericPoint_specializes x.val)).hom b) = f b
    rw [TopCat.Presheaf.germ_stalkSpecializes]
    rfl
  let j := f.codRestrict v.toValuationSubring.toSubring reg
  exact v.ord_coe_unit (Units.map j.toMonoidHom u)

set_option backward.isDefEq.respectTransparency.types false in
/-- If a rational function is locally a square times a regular unit,
every order on the geometric curve is even. The pullback and all
valuations are those of the specified curve model. -/
theorem even_orders_of_local_square_units (M : CurveModel k E) {X : Scheme.{0}} [IsIntegral X]
    (m : M.C ⟶ X) (hm : m (genericPoint M.C) = genericPoint X)
    (V : X.OrderedAffineCover) (u : ∀ i, (Γ(X,V.U i))ˣ) (g : X.functionFieldˣ)
    (localSquare : ∀ (i : V.ι) (η : genericPoint X ∈ V.U i),
      ∃ h : X.functionFieldˣ, g = h^2 * genericUnit η (u i)) :
    let j := M.ffEquiv.symm.toRingHom.comp (rationalPullback m hm).hom
    ∀ v : Place k E, (2:ℤ) ∣ v.ord (j g.val) := by
  intro j v
  obtain ⟨x,rfl⟩ := M.placeOfPoint_bijective.surjective v
  have covered : m x.val ∈ ⨆ i, V.U i := by rw [V.iSup_eq_top]; trivial
  obtain ⟨i,hx⟩ := Opens.mem_iSup.mp covered
  let U := V.U i
  have η : genericPoint X ∈ U := (genericPoint_specializes (m x.val)).mem_open U.isOpen hx
  have η' : genericPoint M.C ∈ m ⁻¹ᵁ U := show m (genericPoint M.C) ∈ U from hm ▸ η
  obtain ⟨h,hg⟩ := localSquare i η
  let a := genericUnit η (u i)
  let b := pullUnits m U (u i)
  have ha : j a.val = M.ffEquiv.symm (genericUnit η' b).val :=
    congrArg M.ffEquiv.symm (ConcreteCategory.congr_hom (germ_rationalPullback m hm U η) (u i).val)
  have ho : (M.placeOfPoint x).ord (j a.val) = 0 := ha ▸ M.ord_genericUnit_of_mem x hx η' b
  have hh : j h.val ≠ 0 := (map_ne_zero _).mpr h.ne_zero
  have hn : j a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have eqn : j g.val = (j h.val * j h.val) * j a.val := by
    rw [hg,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,pow_two]
  refine ⟨(M.placeOfPoint x).ord (j h.val),?_⟩
  rw [eqn,(M.placeOfPoint x).ord_mul (mul_ne_zero hh hh) hn,(M.placeOfPoint x).ord_mul hh hh,ho]
  ring

end AlgebraicCurve.CurveModel

namespace ModularCurve.JZeroNeronObjectAtP
open IgusaScheme
variable {N : ℕ} [NeZero N] {A : ValuationSubring (AlgebraicClosure ℚ)}
local notation "F₀" => modularFunctionFieldFull N
local notation "Xint" => ModularCurve.IgusaScheme N 2
local instance : IsIntegral Xint := IgusaScheme.isIntegral N 2

set_option backward.isDefEq.respectTransparency.types false in
/-- The radicand of the étale normalization is a rational Fourier
function with even order at every geometric place, including the cusps. -/
theorem LevelModel.exists_fourier_radicand_even_orders (M : LevelModel N 2 A)
    {L : (Xint).Modules} (cover : LineKummerCover N L) :
    ∃ (φ : ↥F₀ ≃+* (Xint).functionField) (k : F₀ˣ), φ k.val = cover.radicand.val ∧
      (∀ r : baseRing 2, φ (algebraMap (baseRing 2) F₀ r) = SemistableModel.baseToFunctionField (igusaTo N 2) r) ∧
      (∀ v : Place (AlgebraicClosure ℚ) (modularFunctionFieldBar N), (2:ℤ) ∣ v.ord (rationalFunctionHom F₀ k.val)) ∧
      let a := φ (algebraMap (baseRing 2) F₀ (cover.scalar⁻¹).val * k.val)
      IsFinite (genericMap a).fromNormalization ∧ Etale (genericMap a).fromNormalization := by
  obtain ⟨φ,_,hbase,hgeom⟩ := M.exists_fourier_equiv_geometric_pullback
  let k := Units.map φ.symm.toMonoidHom cover.radicand
  have hk : φ k.val = cover.radicand.val := φ.apply_symm_apply _
  refine ⟨φ,k,hk,hbase,?_,?_⟩
  · intro v
    have even := M.Meta₀.even_orders_of_local_square_units M.geometricProjection
      M.geometricProjection_genericPoint cover.cover cover.frames.coefficient cover.radicand cover.meromorphic v
    change (2:ℤ) ∣ v.ord (M.Meta₀.ffEquiv.symm
      ((rationalPullback M.geometricProjection M.geometricProjection_genericPoint).hom cover.radicand.val)) at even
    rwa [← hk,hgeom,M.Meta₀.ffEquiv.symm_apply_apply] at even
  · dsimp only
    rw [map_mul,hbase,hk]
    exact cover.normalization

end ModularCurve.JZeroNeronObjectAtP
