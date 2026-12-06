import OggCES.GammaOneCuspFourierPeriod
import OggCES.GammaOneFourierCuspEquivalence
import Mathlib.Data.ZMod.QuotientGroup

/-! # Sheets of the j-map and periods of the parabolic action -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup ModularGroup
open scoped MatrixGroups
variable (N : ℕ) [NeZero N]

abbrev CuspSheets (N : ℕ) := SL(2,ℤ) ⧸ projectiveGammaOne N

theorem cuspSheets_finite : Finite (CuspSheets N) := by
  let : (projectiveGammaOne N).FiniteIndex := Subgroup.finiteIndex_of_le
    (show Gamma1 N ≤ projectiveGammaOne N from le_sup_left)
  infer_instance

private theorem signed_left (g a : SL(2,ℤ)) (ha : a ∈ projectiveGammaOne N) :
    fourierCuspPlace N (a*g) = fourierCuspPlace N g := by
  rcases (mem_sup_negative _ _).mp ha with h|h
  · exact fourierCuspPlace_left g a h
  · simpa only [neg_mul,fourierCuspPlace_neg] using fourierCuspPlace_left g (-a) h

/-- A sheet indexed by a left coset maps to the Fourier cusp of its inverse. -/
def cuspOfSheet : CuspSheets N → GeometricCusps N :=
  Quotient.lift (fun a ↦ ⟨fourierCuspPlace N a⁻¹,fourierCuspPlace_pole N a⁻¹⟩) (by
    intro a b rel
    have h : a⁻¹*b ∈ projectiveGammaOne N := QuotientGroup.leftRel_apply.mp rel
    have h' : b⁻¹*a ∈ projectiveGammaOne N := by simpa only [mul_inv_rev,inv_inv] using (projectiveGammaOne N).inv_mem h
    apply Subtype.ext
    have e := signed_left N a⁻¹ (b⁻¹*a) h'
    simpa only [mul_inv_cancel_right] using e.symm)

theorem cuspOfSheet_surjective : Function.Surjective (cuspOfSheet N) := by
  intro v
  obtain ⟨g,eqn⟩ := exists_fourierCuspPlace N v.val v.property
  exact ⟨QuotientGroup.mk g⁻¹,Subtype.ext (by simpa only [inv_inv] using eqn : fourierCuspPlace N g⁻¹⁻¹ = v.val)⟩

def sheetPeriod (q : CuspSheets N) : ℕ := Function.minimalPeriod (fun x : CuspSheets N ↦ T • x) q

def poleMultiplicity (v : GeometricCusps N) : ℕ := (-(v.val.ord (geometricJ N))).toNat

omit [NeZero N] in
theorem poleMultiplicity_pos (v : GeometricCusps N) : 0 < poleMultiplicity N v :=
  by
    have := v.property
    unfold poleMultiplicity
    omega

omit [NeZero N] in
theorem period_dvd_iff (g : SL(2,ℤ)) (k : ℕ) :
    sheetPeriod N (QuotientGroup.mk g⁻¹) ∣ k ↔ g*T^k*g⁻¹ ∈ projectiveGammaOne N := by
  rw [sheetPeriod,← Function.isPeriodicPt_iff_minimalPeriod_dvd,MulAction.isPeriodicPt_smul_iff,eq_comm]
  change (QuotientGroup.mk g⁻¹ : CuspSheets N) = QuotientGroup.mk (T^k*g⁻¹) ↔ _
  rw [QuotientGroup.eq,inv_inv,mul_assoc]

theorem poleMultiplicity_dvd_sheetPeriod (q : CuspSheets N) :
    poleMultiplicity N (cuspOfSheet N q) ∣ sheetPeriod N q := by
  induction q using Quotient.inductionOn with
  | h a =>
    let t := sheetPeriod N (QuotientGroup.mk a)
    have period : a⁻¹*T^t*a ∈ projectiveGammaOne N := by
      simpa only [inv_inv] using (period_dvd_iff N a⁻¹ t).mp (show sheetPeriod N (QuotientGroup.mk a⁻¹⁻¹) ∣ t by simp [t])
    have d := cusp_pole_dvd_period N a⁻¹ (t:ℤ) (by simpa only [zpow_natCast,inv_inv] using period)
    apply Int.natCast_dvd_natCast.mp
    change (((-(fourierCuspPlace N a⁻¹).ord (geometricJ N)).toNat:ℕ):ℤ) ∣ (t:ℤ)
    rwa [Int.toNat_of_nonneg (neg_nonneg.mpr (fourierCuspPlace_pole N a⁻¹).le)]

private theorem fixed_on_orbit (q : CuspSheets N) (z : Subgroup.zpowers T) :
    cuspOfSheet N (z • q) = cuspOfSheet N q := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp z.property
  induction q using Quotient.inductionOn with
  | h a =>
    apply Subtype.ext
    change fourierCuspPlace N (z.val*a)⁻¹ = fourierCuspPlace N a⁻¹
    rw [← hk,mul_inv_rev,← zpow_neg,fourierCuspPlace_translation]

/-- Each translation orbit injects into a geometric cusp fibre. -/
theorem sheetPeriod_le_fibre (q : CuspSheets N) :
    sheetPeriod N q ≤ Nat.card {a : CuspSheets N // cuspOfSheet N a = cuspOfSheet N q} := by
  classical
  let : Finite (CuspSheets N) := cuspSheets_finite N
  let O := MulAction.orbit (Subgroup.zpowers T) q
  have order : sheetPeriod N q = Nat.card O := by
    have e := Nat.card_congr (MulAction.orbitZPowersEquiv T q)
    rw [Nat.card_zmod] at e
    exact e.symm
  rw [order]
  let i : O → {a : CuspSheets N // cuspOfSheet N a = cuspOfSheet N q} := fun v ↦ ⟨v.val,by
    obtain ⟨z,hz⟩ := v.property
    rw [← hz,fixed_on_orbit]⟩
  apply Nat.card_le_card_of_injective i
  intro x y h
  exact Subtype.ext (congrArg (fun b : {a : CuspSheets N // cuspOfSheet N a = cuspOfSheet N q} ↦ b.val) h)

theorem sheetPeriod_pos (q : CuspSheets N) : 0 < sheetPeriod N q := by
  let : Finite (CuspSheets N) := cuspSheets_finite N
  exact Nat.pos_of_ne_zero (NeZero.ne (Function.minimalPeriod (fun x : CuspSheets N ↦ T • x) q))

end OggCES.J1.Cuspidal

