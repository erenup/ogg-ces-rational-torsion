import OggCES.GammaOneHeckeQuotient
import OggCES.GammaOneGeometricCusps
import OggCES.CubicCuspNormalization

/-! # The good-prime Hecke quotient has order zero at the rational cusp at infinity -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier OggCES.J1.Cuspidal
open OggCES.J1.HeckeRelation ModularGroup

/-- Taking an integral-width Laurent expansion in the rational-exponent
Hahn field preserves its leading exponent. -/
theorem width_one_order (x : LaurentSeries ℂ) (hx : x ≠ 0) :
    (laurentAt one_pos x).order = (x.order : ℚ) := by
  let y := laurentAt one_pos x
  have hy : y ≠ 0 := (map_ne_zero _).mpr hx
  have coeff (i : ℤ) : y.coeff (i:ℚ) = x.coeff i := by
    simpa only [Nat.cast_one,div_one] using CDT.WeakFields.laurentAt_coeff_at one_pos x i
  have lead : y.coeff (x.order:ℚ) ≠ 0 := (coeff _).symm ▸ HahnSeries.coeff_order_eq_zero.not.mpr hx
  have nz := HahnSeries.coeff_order_eq_zero.not.mpr hy
  have index : ∃ i : ℤ, (i:ℚ) = y.order := by
    by_contra! no
    exact nz (CDT.WeakFields.laurentAt_coeff_off one_pos x (by simpa only [Nat.cast_one,div_one] using no))
  obtain ⟨i,hi⟩ := index
  have first : x.coeff i ≠ 0 := by rw [← coeff,hi]; exact nz
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero lead)
  change (x.order : ℚ) ≤ y.order
  rw [← hi]
  exact_mod_cast HahnSeries.order_le_of_coeff_ne_zero first

variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "F" => x1FunctionField N
local notation "ι" => rationalFunctionHom F

/-- The width-one Fourier order agrees with the normalized geometric order
in the same rational parameter, even for functions with a pole there. -/
theorem tower_infinity_order (N : ℕ) [NeZero N] (f : x1FunctionField N) (hf : f ≠ 0) :
    (towerEmbedding N f).val.val.order =
      ((infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) f) : ℚ) := by
  rw [towerEmbedding_val,width_one_order _ ((map_ne_zero _).mpr (fun h ↦ hf (Subtype.ext h))),infinity_order]
  change ((FourierBaseChange.coefficients ℂ f.val).order : ℚ) = ((coeffEmb (AlgebraicClosure ℚ) f.val).order : ℚ)
  rw [← UpstreamModular.coeffEmb_eq]
  change ((coeffMap (algebraMap ℚ ℂ) f.val).order : ℚ) =
    ((coeffMap (algebraMap ℚ (AlgebraicClosure ℚ)) f.val).order : ℚ)
  rw [order_coeffMap (algebraMap ℚ ℂ).injective,order_coeffMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective]

private theorem order_product {I : Type*} (s : Finset I) (u : I → PuiseuxAmbient) (nz : ∀ i, u i ≠ 0) :
    (∏ i ∈ s, u i).order = ∑ i ∈ s, (u i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,HahnSeries.order_mul (nz i)
      (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ nz j)),ih]

omit [Fact r.Prime] in
private theorem multiplied_order (hr : 0<r) (x : tower) (hx : x ≠ 0) :
    (towerMultiply hr x).val.order = (r:ℚ)*x.val.order := by
  have h := CubicDescent.divide_order hr (towerMultiply hr x) ((map_ne_zero _).mpr hx)
  rw [towerDivide_multiply] at h
  exact (div_eq_iff (by exact_mod_cast hr.ne' : (r:ℚ) ≠ 0)).mp h.symm |>.trans (mul_comm _ _)

/-- At infinity the r translated branches contribute ord(f) in total and
the dilated branch contributes r times the order of the diamond translate. -/
theorem infinity_order_onFunctions (good : r.Coprime N) (f : Fˣ) :
    (infinityPlace N).ord (ι (onFunctions good f.val)) =
      (infinityPlace N).ord (ι f.val) +
        (r:ℤ)*(infinityPlace N).ord (ι (Diamond.pullback N (ZMod.unitOfCoprime r good) f.val)) := by
  let h := (Fact.out : r.Prime).pos
  let a := (towerEmbedding N f.val).val
  let g := Diamond.pullback N (ZMod.unitOfCoprime r good) f.val
  let b := (towerEmbedding N g).val
  let c (j : ZMod r) := modularSlash (T^(j.val:ℤ)) (towerDivide h a)
  have nz (x : x1FunctionField N) (nx : x ≠ 0) : (towerEmbedding N x).val ≠ 0 :=
    (map_ne_zero ((slashFixed (CongruenceSubgroup.Gamma1 N)).subtype.comp (towerEmbedding N))).mpr nx
  have na := nz f.val f.ne_zero
  have ng : g ≠ 0 := (map_ne_zero _).mpr f.ne_zero
  have nb := nz g ng
  have nc (j : ZMod r) : (c j).val ≠ 0 := (map_ne_zero tower.subtype).mpr
    ((map_ne_zero (modularSlash _)).mpr ((map_ne_zero (towerDivide h)).mpr na))
  have branchOrder (j : ZMod r) : (c j).val.order = a.val.order/r := by
    rw [show c j = _ from rfl,DyadicCharacter.slashT_val,DyadicCharacter.order_twist,CubicDescent.divide_order h a na]
  have exp := congrArg (fun y : tower ↦ y.val.order) (tower_onFunctions good f.val)
  change (towerEmbedding N (onFunctions good f.val)).val.val.order =
    (tower.subtype (towerMultiply h b * ∏ j : ZMod r, c j)).order at exp
  have nm : (towerMultiply h b).val ≠ 0 := (map_ne_zero tower.subtype).mpr ((map_ne_zero (towerMultiply h)).mpr nb)
  have np : (∏ j : ZMod r, (c j).val) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ nc j)
  rw [map_mul,map_prod] at exp
  change (towerEmbedding N (onFunctions good f.val)).val.val.order =
    ((towerMultiply h b).val * ∏ j : ZMod r, (c j).val).order at exp
  rw [HahnSeries.order_mul nm np,order_product Finset.univ (fun j ↦ (c j).val) nc] at exp
  simp only [branchOrder,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at exp
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast h.ne'
  rw [multiplied_order h b nb,show (r:ℚ)*(a.val.order/r) = a.val.order by field_simp,
    add_comm,tower_infinity_order N _ (onFunctions_ne_zero good f.ne_zero)] at exp
  change _ = (towerEmbedding N f.val).val.val.order + (r:ℚ)*(towerEmbedding N g).val.val.order at exp
  rw [tower_infinity_order N _ f.ne_zero,tower_infinity_order N _ ng] at exp
  exact_mod_cast exp

private def infinityOrderHom (N : ℕ) : Additive (x1FunctionField N)ˣ →+ ℤ where
  toFun x := (infinityPlace N).ord ((rationalFunctionHom (x1FunctionField N)) x.toMul.val)
  map_zero' := by change (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) 1) = 0; rw [map_one,Place.ord_one]
  map_add' x y := by
    change (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) (x.toMul.val * y.toMul.val)) = _
    rw [map_mul,Place.ord_mul _ ((map_ne_zero (rationalFunctionHom (x1FunctionField N))).mpr x.toMul.ne_zero) ((map_ne_zero (rationalFunctionHom (x1FunctionField N))).mpr y.toMul.ne_zero)]

/-- Every rational f has Hecke quotient of order zero at ∞, with arbitrary cusp order of f. -/
theorem quotient_order_infinity (good : r.Coprime N) (f : Fˣ) :
    (infinityPlace N).ord (ι (quotient good f).val) = 0 := by
  let o := infinityOrderHom N
  let t := Units.map (onFunctions good) f
  let g := translate N (ZMod.unitOfCoprime r good) f
  have law : o (.ofMul t) = o (.ofMul f) + r • o (.ofMul g) := by
    rw [nsmul_eq_mul]
    exact infinity_order_onFunctions good f
  change o (.ofMul (t / (f*g^r))) = 0
  rw [ofMul_div,ofMul_mul,ofMul_pow,map_sub,map_add,map_nsmul,law,sub_self]

end OggCES.J1.GoodHecke

