import OggCES.SectionKummerRadicand
import OggCES.LineDivisorCoordinates
import OggCES.ModularLineCoverOrders

/-! # Orders of a square radicand computed in line-bundle coordinates -/

noncomputable section
open AlgebraicGeometry AlgebraicCurve CategoryTheory TopologicalSpace
open OggCES.GenericFibre OggCES.DyadicPicard Scheme.Modules
namespace OggCES.DyadicPicard.SectionRadicand
variable {X : Scheme.{0}} [IsIntegral X] {L : X.Modules}
  {k F : Type} [Field k] [Field F] [Algebra k F]

set_option backward.isDefEq.respectTransparency.types false in
/-- The half of the divisor of the constructed radicand is the divisor of the
line coordinates plus the principal divisor of the value of its origin frame. -/
theorem orders_from_line_coordinates (d : SectionRadicand L) (M : CurveModel k F)
    (m : M.C ⟶ X) (hm : m (genericPoint M.C) = genericPoint X)
    (C : M.FrameCoordinates ((pullback m).obj L)) :
    let j := M.ffEquiv.symm.toRingHom.comp (rationalPullback m hm).hom
    ∃ a : Fˣ, ∀ w : Place k F,
      w.ord (j d.radicand.val) = 2 * (C.divisor w + w.ord a.val) := by
  intro j
  let U := d.cover.U d.origin
  have origin : genericPoint M.C ∈ m ⁻¹ᵁ U := show m (genericPoint M.C) ∈ U from hm ▸ d.origin_generic
  have : Nonempty (m ⁻¹ᵁ U) := ⟨⟨_,origin⟩⟩
  let sec (i : d.cover.ι) := pullbackLocalSection m (d.sectionAt i)
  have frames (i : d.cover.ι) : IsFrameOn (sec i) (m ⁻¹ᵁ d.cover.U i) := (d.frame i).pullbackLocalSection m
  let a := C.value (m ⁻¹ᵁ U) (sec d.origin)
  have an : a ≠ 0 := C.value_frame_ne_zero (frames d.origin)
  refine ⟨Units.mk0 a an,?_⟩
  intro w
  obtain ⟨x,rfl⟩ := M.placeOfPoint_bijective.surjective w
  let w := M.placeOfPoint x
  have covered : m x.val ∈ ⨆ i, d.cover.U i := by rw [d.cover.iSup_eq_top]; trivial
  obtain ⟨i,hx⟩ := Opens.mem_iSup.mp covered
  let V := d.cover.U i
  let W := U ⊓ V
  have η : genericPoint X ∈ V := (genericPoint_specializes (m x.val)).mem_open V.isOpen hx
  have ηW : genericPoint X ∈ W := ⟨d.origin_generic,η⟩
  have yw : genericPoint M.C ∈ m ⁻¹ᵁ W := show m (genericPoint M.C) ∈ W from hm ▸ ηW
  have yv : genericPoint M.C ∈ m ⁻¹ᵁ V := show m (genericPoint M.C) ∈ V from hm ▸ η
  have neW : Nonempty (m ⁻¹ᵁ W) := ⟨⟨_,yw⟩⟩
  have neV : Nonempty (m ⁻¹ᵁ V) := ⟨⟨_,yv⟩⟩
  obtain ⟨b,changeFrame,changeSquare⟩ := d.change_on_origin i η
  let B := genericUnit ηW b
  let v := genericUnit η (d.coefficient i)
  have pullValue {O : X.Opens} (hO : genericPoint X ∈ O) (c : (Γ(X,O))ˣ) :
      j (genericUnit hO c).val = M.ffEquiv.symm
        (genericUnit (show genericPoint M.C ∈ m ⁻¹ᵁ O from (show m (genericPoint M.C) ∈ O from hm ▸ hO))
          (pullUnits m O c)).val :=
    congrArg M.ffEquiv.symm (ConcreteCategory.congr_hom (germ_rationalPullback m hm O hO) c.val)
  have unitOrder : w.ord (j v.val) = 0 :=
    (congrArg w.ord (pullValue η (d.coefficient i))).trans (M.ord_genericUnit_of_mem x hx yv (pullUnits m V (d.coefficient i)))
  have secEq : lineRes (m.preimage_mono (inf_le_left : W ≤ U)) (sec d.origin) =
      (m.app W).hom b.val • lineRes (m.preimage_mono (inf_le_right : W ≤ V)) (sec i) := by
    dsimp only [lineRes,sec]
    rw [map_homOfLE_pullbackLocalSection m (inf_le_left : W ≤ U),
      map_homOfLE_pullbackLocalSection m (inf_le_right : W ≤ V)]
    change pullbackLocalSection m (lineRes inf_le_left (d.sectionAt d.origin)) =
      (m.app W).hom b.val • pullbackLocalSection m (lineRes inf_le_right (d.sectionAt i))
    rw [changeFrame,pullbackLocalSection_smul]
  let y := C.value (m ⁻¹ᵁ V) (sec i)
  have yn : y ≠ 0 := C.value_frame_ne_zero (frames i)
  have ar : a = j B.val * y := by
    have e := congrArg (C.value (m ⁻¹ᵁ W)) secEq
    rw [C.scalar] at e
    unfold lineRes at e
    rw [C.restrict _ _ _ neW,C.restrict _ _ _ neW] at e
    exact e.trans (congrArg (· * y) (pullValue ηW b).symm)
  have bo : j B.val ≠ 0 := (map_ne_zero _).mpr B.ne_zero
  have vo : j v.val ≠ 0 := (map_ne_zero _).mpr v.ne_zero
  have eg : j d.radicand.val = (j B.val * j B.val) * j v.val := by
    rw [changeSquare,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,pow_two]
  have gOrder : w.ord (j d.radicand.val) = w.ord (j B.val) + w.ord (j B.val) := by
    rw [eg,w.ord_mul (mul_ne_zero bo bo) vo,w.ord_mul bo bo,unitOrder,add_zero]
  have aOrder : w.ord a = w.ord (j B.val) + w.ord y := ar ▸ w.ord_mul bo yn
  have yOrder : w.ord y = -C.divisor w := C.order x (m ⁻¹ᵁ V) (sec i) hx (frames i)
  change w.ord (j d.radicand.val) = 2 * (C.divisor w + w.ord a)
  omega

end OggCES.DyadicPicard.SectionRadicand
