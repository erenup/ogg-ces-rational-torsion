import OggCES.CubicTranslationCharacter

/-! # The uniquely normalized root of the translated quotient -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter ModularGroup
open scoped MatrixGroups
local notation "A" => modularGroupAction

/-- A Fourier germ of order zero with constant coefficient one. -/
def Normalized (z : tower) : Prop := z.val.order=0 ∧ z.val.leadingCoeff=1

theorem Normalized.coeff {z : tower} (hz : Normalized z) : z.val.coeff 0=1 := by
  simpa only [HahnSeries.leadingCoeff_eq,hz.1] using hz.2

theorem Normalized.ne {z : tower} (hz : Normalized z) : z ≠ 0 := by
  intro ze
  have h := hz.coeff
  rw [ze] at h
  exact zero_ne_one h

theorem Normalized.mul {y z : tower} (hy : Normalized y) (hz : Normalized z) : Normalized (y*z) := by
  have ny : y.val ≠ 0 := fun e ↦ hy.ne (Subtype.ext e)
  have nz : z.val ≠ 0 := fun e ↦ hz.ne (Subtype.ext e)
  change (y.val*z.val).order=0 ∧ (y.val*z.val).leadingCoeff=1
  rw [HahnSeries.order_mul ny nz,HahnSeries.leadingCoeff_mul,hy.1,hz.1,hy.2,hz.2,zero_add,one_mul]
  exact ⟨rfl,rfl⟩

private theorem integer_phase (χ : cuspCharacters) (k : ℤ) : χ.val (Multiplicative.ofAdd (k:ℚ))=1 := by
  have e : Multiplicative.ofAdd (k:ℚ) = (Multiplicative.ofAdd (1:ℚ))^k := by
    apply Multiplicative.toAdd.injective
    simp [zsmul_eq_mul]
  rw [e,map_zpow,χ.property,one_zpow]

private theorem translate_coeff (x : tower) (q : ℚ) :
    (A T x).val.coeff q = ((integralCharacter (-1)).val (Multiplicative.ofAdd q):ℂ)*x.val.coeff q := by
  change (modularSlash T⁻¹ x).val.coeff q = _
  rw [← zpow_neg_one T,modularSlash_parabolic]
  rfl

theorem translate_order (x : tower) (nx : x ≠ 0) : (A T x).val.order=x.val.order := by
  have nx' : x.val ≠ 0 := fun e ↦ nx (Subtype.ext e)
  have nt : (A T x).val ≠ 0 := fun e ↦ ((map_ne_zero _).mpr nx) (Subtype.ext e)
  have first := HahnSeries.coeff_order_eq_zero.not.mpr nx'
  have second := HahnSeries.coeff_order_eq_zero.not.mpr nt
  rw [translate_coeff] at second
  have low : x.val.coeff (A T x).val.order ≠ 0 := fun e ↦ second (by rw [e,mul_zero])
  apply le_antisymm _ (HahnSeries.order_le_of_coeff_ne_zero low)
  apply HahnSeries.order_le_of_coeff_ne_zero
  rw [translate_coeff]
  exact mul_ne_zero (Units.ne_zero _) first

theorem integral_translate_lead (x : tower) (nx : x ≠ 0) (k : ℤ) (ord : x.val.order=k) :
    (A T x).val.leadingCoeff=x.val.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq,translate_order x nx,ord,translate_coeff,
    integer_phase,Units.val_one,one_mul]

theorem Normalized.translate {z : tower} (hz : Normalized z) : Normalized (A T z) :=
  ⟨(translate_order z hz.ne).trans hz.1,(integral_translate_lead z hz.ne 0 (by simpa only [Int.cast_zero] using hz.1)).trans hz.2⟩

theorem galois_coeff_zero (σ : algebraicConstants ≃ₐ[ℚ] algebraicConstants) (z : tower)
    (h : z.val.coeff 0=1) : (towerGalois σ z).val.coeff 0=1 := by
  change complexLift σ (z.val.coeff 0)=1
  rw [h,map_one]

/-- One coefficient normalizes all choices of a cubic root, even when
the comparison is made after a coefficient automorphism. -/
theorem eq_of_cube_and_coeff {z w : tower} (hz : z.val.coeff 0=1) (hw : w.val.coeff 0=1)
    (power : z^3=w^3) : z=w := by
  have nw : w ≠ 0 := by
    intro ze; rw [ze] at hw; exact zero_ne_one hw
  obtain ⟨u,eqn,_⟩ := existsUnique_towerScalar (y:=z/w) (by rw [div_pow,power,div_self (pow_ne_zero _ nw)])
  have rep : z=towerScalar u*w := by rw [eqn,div_mul_cancel₀ _ nw]
  have at_zero := congrArg (fun t:tower ↦ t.val.coeff 0) rep
  change z.val.coeff 0 = ((towerScalar u).val*w.val).coeff 0 at at_zero
  rw [towerScalar_val,HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,hz,hw,mul_one] at at_zero
  have hu : u=1 := Subtype.ext (Units.ext at_zero.symm)
  rwa [hu,map_one,one_mul] at rep

/-- If the original cusp order is a multiple of three, the divided
function has integral order. This is the order after the actual z/3 map. -/
theorem divide_order {r : ℕ} (hr : 0<r) (x : tower) (nx : x ≠ 0) :
    (towerDivide hr x).val.order=x.val.order/r := by
  let z := towerDivide hr x
  have nx' : x.val ≠ 0 := fun eqn ↦ nx (Subtype.ext eqn)
  have nz : z.val ≠ 0 := fun eqn ↦ ((map_ne_zero _).mpr nx) (Subtype.ext eqn)
  have a := HahnSeries.coeff_order_eq_zero.not.mpr nx'
  have b := HahnSeries.coeff_order_eq_zero.not.mpr nz
  have upper : z.val.coeff (x.val.order/r) ≠ 0 := by
    change (divideHahn hr x.val).coeff _ ≠ 0
    rwa [divideHahn_coeff]
  have lower : x.val.coeff (z.val.order*r) ≠ 0 := by
    rw [← divideHahn_coeff hr x.val (z.val.order*r),mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne' : (r:ℚ)≠0)]
    exact b
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero upper)
    ((div_le_iff₀ (by exact_mod_cast hr : 0<(r:ℚ))).mpr (HahnSeries.order_le_of_coeff_ne_zero lower))

theorem normalize_translation_root {M : ℕ} {x y : tower} (nx : x ≠ 0)
    (ord : ∃ k : ℤ, x.val.order=k) (root : y^3=A T x/x)
    {χ : descentSubgroup M 3 →* MuThree} (law : Multiplier _ y χ) :
    ∃ z : tower, z^3=A T x/x ∧ Normalized z ∧ Multiplier _ z χ := by
  obtain ⟨k,hk⟩ := ord
  have nx' : x.val ≠ 0 := fun e ↦ nx (Subtype.ext e)
  have ny := root_ne nx root
  have ny' : y.val ≠ 0 := fun e ↦ ny (Subtype.ext e)
  have equation : (y.val^3)*x.val=(A T x).val := congrArg Subtype.val ((eq_div_iff nx).mp root)
  have orders := congrArg HahnSeries.order equation
  rw [HahnSeries.order_mul (pow_ne_zero _ ny') nx',HahnSeries.order_pow,translate_order x nx,nsmul_eq_mul] at orders
  change (3:ℚ)*y.val.order+x.val.order=x.val.order at orders
  have oy : y.val.order=0 := by linarith only [orders]
  let a := y.val.leadingCoeff
  have na : a ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr ny'
  have lead := congrArg HahnSeries.leadingCoeff equation
  rw [HahnSeries.leadingCoeff_mul,integral_translate_lead x nx k hk] at lead
  have cub : a^3=1 := by
    have id : (y.val^3).leadingCoeff=1 := mul_right_cancel₀ (HahnSeries.leadingCoeff_ne_zero.mpr nx')
      (lead.trans (one_mul _).symm)
    simpa only [pow_succ,pow_zero,HahnSeries.leadingCoeff_mul,HahnSeries.leadingCoeff_one,a] using id
  let u : MuThree := ⟨Units.mk0 a na,Units.ext cub⟩
  let z := towerScalar u⁻¹*y
  have zp : z^3=y^3 := by
    change (towerScalar u⁻¹*y)^3=y^3
    rw [mul_pow,← map_pow,muThree_pow,map_one,one_mul]
  have val : z.val = HahnSeries.C a⁻¹*y.val := by
    change (towerScalar u⁻¹).val*y.val=_
    rw [towerScalar_val]; rfl
  have oc : z.val.order=0 := by
    rw [val,HahnSeries.order_mul ((map_ne_zero _).mpr (inv_ne_zero na)) ny',HahnSeries.order_C,oy,add_zero]
  refine ⟨z,zp.trans root,⟨oc,?_⟩,multiplier_congr_cube ny zp law⟩
  rw [HahnSeries.leadingCoeff_eq,oc,val,HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,← oy,← HahnSeries.leadingCoeff_eq]
  exact inv_mul_cancel₀ na

end OggCES.J0.CubicDescent
