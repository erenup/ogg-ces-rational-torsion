import OggCES.GammaOneYangDiamond

/-! # Distinguishing the rational diamond cusps by a modular unit -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 OggCES.J1.Yang
open CongruenceFourier UpperHalfPlane ModularForm
open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

/-- Pulling the single powered Yang unit back by the inverse diamond indexed by a
gives the single factor with characteristic a, for a in the lower half interval. -/
theorem pullback_single_yang (odd : Odd N) (one : 1 ∈ indices N)
    (d : (ZMod N)ˣ) (hd : d.val.val ∈ indices N) :
    Diamond.pullback N d⁻¹ (rationalFunction N odd (singlePower N 1) (singlePower_lattice one)).val =
      (rationalFunction N odd (singlePower N d.val.val) (singlePower_lattice hd)).val := by
  have cop := ZMod.val_coe_unit_coprime d
  obtain ⟨γ,mem,topLeft⟩ :=
    P2MW.S_ModularCurve_exists_monoidHom_diamondAut_mem_xHFunctionField_iff.X1DiamondGalois.exists_gamma0_apply_eq cop
  apply (Fourier.towerEmbedding N).injective
  apply Subtype.ext
  rw [Diamond.pullback,inv_inv,Diamond.tower_diamondAut N cop mem topLeft,
    towerEmbedding_rationalFunction,towerEmbedding_rationalFunction,modularSlash_value]
  apply TowerGenerator.value_eq_of_function_eq
  funext z
  rw [TowerGenerator.slash_f,SL_slash_apply,neg_zero,zpow_zero,mul_one]
  change product N _ (singlePower N 1) (γ • z) = product N _ (singlePower N d.val.val) z
  rw [singlePower_product one,singlePower_product hd,single_factor_slash γ mem,topLeft,ZMod.natCast_zmod_val]

theorem rational_diamond_yang_order (odd : Odd N) (one : 1 ∈ indices N)
    (d : (ZMod N)ˣ) (hd : d.val.val ∈ indices N) :
    (Diamond.pointAction N d⁻¹ • infinityPlace N).ord
      (rationalFunctionHom (x1FunctionField N) (rationalFunction N odd (singlePower N 1) (singlePower_lattice one)).val) =
        bernoulliNumerator N d.val.val := by
  rw [← Diamond.order_pullback,pullback_single_yang odd one d hd,rationalFunction_infinityOrder,
    singlePower_infinityOrder hd]

omit [NeZero N] in
/-- On 1 through (N−1)/2 the Bernoulli orders are pairwise distinct. -/
theorem bernoulli_order_injective {a b : ℕ} (ha : a ∈ indices N) (hb : b ∈ indices N)
    (e : bernoulliNumerator N a = bernoulliNumerator N b) : a = b := by
  obtain ⟨_,ab⟩ := Finset.mem_Icc.mp (show a ∈ Finset.Icc 1 ((N-1)/2) from ha)
  obtain ⟨_,bb⟩ := Finset.mem_Icc.mp (show b ∈ Finset.Icc 1 ((N-1)/2) from hb)
  have positive : 0 < a := (Finset.mem_Icc.mp ha).1
  have neg : (a:ℤ)+b-N < 0 := by omega
  have zero : 6*((a:ℤ)-b)*((a:ℤ)+b-N) = 0 := by
    unfold bernoulliNumerator at e
    linear_combination e
  obtain h | h := mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right neg.ne)
  · norm_num at h
  · omega

variable (p : ℕ) [Fact p.Prime]

/-- An index in the lower half interval labels a unit modulo the prime p. -/
def primeLabelUnit (a : ↥(indices p)) : (ZMod p)ˣ :=
  let h := Finset.mem_Icc.mp (show a.val ∈ Finset.Icc 1 ((p-1)/2) from a.property)
  ZMod.unitOfCoprime a.val ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm

theorem primeLabelUnit_index (a : ↥(indices p)) : (primeLabelUnit p a).val.val = a.val := by
  have h := Finset.mem_Icc.mp (show a.val ∈ Finset.Icc 1 ((p-1)/2) from a.property)
  change (a.val : ZMod p).val = a.val
  exact ZMod.val_natCast_of_lt (by omega)

/-- The actual rational cusp with numerator a. -/
def primeRationalCusp (a : ↥(indices p)) : GeometricPlace p :=
  Diamond.pointAction p (primeLabelUnit p a)⁻¹ • infinityPlace p

theorem primeRationalCusp_order (a : ↥(indices p)) :
    (primeRationalCusp p a).ord (geometricJ p) = -1 :=
  (Diamond.order_j p _ _).trans (infinity_order_j p)

theorem primeRationalCusp_fixed (a : ↥(indices p)) (τ : GaloisGroup) :
    arithmeticGalois (x1FunctionField p) τ • primeRationalCusp p a = primeRationalCusp p a :=
  (Diamond.rational_cusp_image p _ _ (infinity_pole p) (infinity_fixed p)).2 τ

/-- At prime level the (p−1)/2 labelled rational cusps are distinct places
of the geometric curve. -/
theorem primeRationalCusp_injective (large : 5 ≤ p) : Function.Injective (primeRationalCusp p) := by
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  intro a b eqn
  have eval (u : ↥(indices p)) : (primeRationalCusp p u).ord
      (rationalFunctionHom (x1FunctionField p) (rationalFunction p odd (singlePower p 1) (singlePower_lattice one)).val) =
      bernoulliNumerator p u.val := by
    have hd : (primeLabelUnit p u).val.val ∈ indices p := (primeLabelUnit_index p u).symm ▸ u.property
    simpa only [primeRationalCusp,primeLabelUnit_index] using rational_diamond_yang_order odd one (primeLabelUnit p u) hd
  apply Subtype.ext
  exact bernoulli_order_injective a.property b.property (by rw [← eval a,eqn,eval b])

end OggCES.J1.Cuspidal

