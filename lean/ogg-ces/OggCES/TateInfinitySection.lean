import OggCES.SmoothNormalizedModel

/-! The Fourier expansion at infinity as a formal arc on the normalized
compact curve, and its rational value at the origin. -/

section
noncomputable section

namespace OggCES.J0.InfinitySection

open GlobalTate NormalizedCharts PowerSeries AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (k : Type) [Field k] [CharZero k]

abbrev inclusion : PowerSeries k →ₐ[k] LaurentSeries k :=
  { HahnSeries.ofPowerSeries ℤ k with commutes' := fun _ ↦ rfl }

/-- The reciprocal j-coordinate has a simple zero at q = 0. -/
theorem inverse_j_series : ∃ b : PowerSeries k, inclusion k b = (j k)⁻¹ ∧
    constantCoeff b = 0 ∧ coeff 1 b = 1 := by
  let U := map (Int.castRingHom k) JFourier.unitSeries
  have hc : constantCoeff U = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,JFourier.unitSeries_constant,map_one]
  have hu : IsUnit U := isUnit_iff_constantCoeff.mpr (hc ▸ isUnit_one)
  let w := hu.unit
  have hw : w.val = U := hu.unit_spec
  have hwinv : constantCoeff (w⁻¹.val) = 1 := by
    calc
      _ = constantCoeff w.val * constantCoeff (w⁻¹.val) := by rw [hw,hc,one_mul]
      _ = 1 := by rw [← map_mul,w.mul_inv,map_one]
  refine ⟨X * w⁻¹.val,?_,by simp,by simp [hwinv]⟩
  have hj : j k = inclusion k U / inclusion k X := by
    change j k = HahnSeries.ofPowerSeries ℤ k U / HahnSeries.ofPowerSeries ℤ k X
    simpa [j,IntegralFourier.substitute_one,U] using JFourier.asLaurent_dilated k 1 one_ne_zero
  rw [hj,inv_div,map_mul,← hw,div_eq_mul_inv]
  congr 1
  exact map_units_inv (inclusion k) w

omit [CharZero k] in
/-- Integral elements over a coordinate with a Taylor series again have
Taylor series, inside the Laurent field. -/
theorem integral_series {F : Type} [Field F] [Algebra k F] (i : F →ₐ[k] LaurentSeries k)
    (a : F) (ha : i a ∈ (inclusion k).range) (x : normalizedAt k {a}) :
    i x.val ∈ (inclusion k).range := by
  let c := inclusion k
  let e := AlgEquiv.ofInjective c HahnSeries.ofPowerSeries_injective
  have hbase : line k a ≤ c.range.comap i := by
    apply Algebra.adjoin_le
    rintro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ha
  let f : line k a →ₐ[k] c.range := (i.comp (line k a).val).codRestrict c.range fun x ↦ hbase x.property
  let g := e.symm.toAlgHom.comp f
  have hs : c.toRingHom.comp g.toRingHom = i.toRingHom.comp (algebraMap (line k a) F) := by
    apply RingHom.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply (f x))
  have hh := (show (algebraMap (line k a) F).IsIntegralElem x.val from x.property).map i.toRingHom
  rw [← hs] at hh
  exact (IsIntegrallyClosed.isIntegral_iff (R := PowerSeries k)).mp hh.of_comp

variable (N : ℕ) (hn : N ≠ 0)

abbrev embedding : field k N hn →ₐ[k] LaurentSeries k := (field k N hn).val

theorem parameter_inv_eq : embedding k N hn (parameter k N hn)⁻¹ = (j k)⁻¹ := by
  rw [map_inv₀]
  exact congrArg Inv.inv (polynomialBase_X k N hn)

/-- Taylor expansion on the full inverse chart, including every element of
its integral closure. -/
def taylor : reciprocalChart k N hn →ₐ[k] PowerSeries k :=
  let i := embedding k N hn
  let c := inclusion k
  let e := AlgEquiv.ofInjective c HahnSeries.ofPowerSeries_injective
  e.symm.toAlgHom.comp ((i.comp (reciprocalChart k N hn).val).codRestrict c.range fun x ↦
    integral_series k i (parameter k N hn)⁻¹ (by
      rw [parameter_inv_eq]
      obtain ⟨b,hb,-⟩ := inverse_j_series k
      exact ⟨b,hb⟩) x)

theorem coe_taylor (x : reciprocalChart k N hn) :
    inclusion k (taylor k N hn x) = x.val.val := by
  let e := AlgEquiv.ofInjective (inclusion k) HahnSeries.ofPowerSeries_injective
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The Tate coordinate maps the local inverse j-coordinate to a simple zero. -/
theorem taylor_inverse_coordinate :
    let z : reciprocalChart k N hn := normalizedCoordinate k (parameter k N hn)⁻¹
    constantCoeff (taylor k N hn z) = 0 ∧ coeff 1 (taylor k N hn z) = 1 := by
  dsimp only
  obtain ⟨b,hb,hzero,hone⟩ := inverse_j_series k
  suffices taylor k N hn (normalizedCoordinate k (parameter k N hn)⁻¹) = b by
    rw [this]
    exact ⟨hzero,hone⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change inclusion k (taylor k N hn _) = inclusion k b
  exact (coe_taylor k N hn (normalizedCoordinate k (parameter k N hn)⁻¹)).trans
    ((parameter_inv_eq k N hn).trans hb.symm)

/-- The origin of the Tate expansion on the reciprocal normalization. -/
def evaluate : reciprocalChart k N hn →ₐ[k] k :=
  (show PowerSeries k →ₐ[k] k from { constantCoeff with commutes' := fun r ↦ constantCoeff_C r }).comp (taylor k N hn)

/-- The formal Tate arc in the compactification. -/
def arc : Spec (.of (PowerSeries k)) ⟶ model k N hn :=
  Spec.map (CommRingCat.ofHom (taylor k N hn).toRingHom) ≫
    secondOpen k (parameter k N hn) (parameter_ne_zero k N hn)

/-- The rational cusp at q = 0 of this normalized curve. -/
def point : Spec (.of k) ⟶ model k N hn :=
  Spec.map (CommRingCat.ofHom (evaluate k N hn).toRingHom) ≫
    secondOpen k (parameter k N hn) (parameter_ne_zero k N hn)

set_option backward.isDefEq.respectTransparency false in
theorem at_origin :
    Spec.map (CommRingCat.ofHom (constantCoeff (R := k))) ≫ arc k N hn = point k N hn := by
  dsimp only [arc,point]
  rw [← Category.assoc,← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem is_section : point k N hn ≫ modelToConstants k N hn = 𝟙 _ := by
  change (_ ≫ colimit.ι (chartDiagram k N hn) WalkingSpan.right) ≫
    colimit.desc _ (constantCocone k N hn) = _
  rw [Category.assoc,colimit.ι_desc]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (evaluate k N hn).commutes)

theorem closed_point : IsClosedImmersion (point k N hn) :=
  isClosedImmersion_of_comp_eq_id (modelToConstants k N hn) _ (is_section k N hn)

open scoped TensorProduct

private def extendHom {L A B : Type} [Field L] [CharZero L] [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra L B] (e : L ⊗[ℚ] A ≃ₐ[L] B) : A →+* B :=
  e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

def extend : reciprocalChart ℚ N hn →+* reciprocalChart k N hn :=
  extendHom (L := k) (A := ↑(reciprocalChart ℚ N hn)) (B := ↑(reciprocalChart k N hn))
    (reciprocalChartEquiv k N hn)

theorem extend_field (x : reciprocalChart ℚ N hn) :
    (extend k N hn x).val = FourierGalois.rationalInclusion k N hn x.val := by
  change chartMap k N hn (reciprocalChart ℚ N hn) ((1 : k) ⊗ₜ[ℚ] x) = _
  rw [chartMap_pure,map_one,one_mul]

/-- The arc on any constant extension is given by changing the rational
Taylor coefficients. -/
theorem taylor_extend (x : reciprocalChart ℚ N hn) :
    taylor k N hn (extend k N hn x) = PowerSeries.map (algebraMap ℚ k) (taylor ℚ N hn x) := by
  ext n
  calc
    _ = (inclusion k (taylor k N hn (extend k N hn x))).coeff (n : ℤ) :=
      (LaurentSeries.coeff_coe_powerSeries _ _).symm
    _ = ((extend k N hn x).val.val).coeff (n : ℤ) := by rw [coe_taylor]
    _ = (x.val.val.coeff (n : ℤ) : k) := by rw [extend_field]; rfl
    _ = _ := by
      rw [← coe_taylor ℚ N hn x,PowerSeries.coeff_map]
      exact congrArg (Rat.castHom k) (LaurentSeries.coeff_coe_powerSeries _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The rational point at infinity is compatible with the canonical
constant-field pullback square of the compact scheme. -/
theorem point_extend :
    point k N hn ≫ modelToRational k N hn = constantProjection ℚ k ≫ point ℚ N hn := by
  change (_ ≫ colimit.ι _ WalkingSpan.right) ≫ colimMap (changeDiagram k N hn) =
    _ ≫ _ ≫ colimit.ι _ WalkingSpan.right
  rw [Category.assoc,ι_colimMap,← Category.assoc,← Category.assoc]
  congr 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  erw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change constantCoeff (taylor k N hn (extend k N hn x)) =
    algebraMap ℚ k (constantCoeff (taylor ℚ N hn x))
  rw [taylor_extend,← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply]

end OggCES.J0.InfinitySection
