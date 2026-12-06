import OggCES.GammaOneFourierCuspPlaces
import Theorems.Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_of_ne_top
import Theorems.Thm_AlgebraicCurve_RationalFunctionField_eq_placeInfty_of_ord_X_neg

/-! # Extending pole valuations and their common restriction to the j-line -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Fourier OggCES.J1.GoodHecke
open scoped MatrixGroups IntermediateField

/-- Extension of valuation rings along a field embedding. -/
theorem exists_valuation_extension_map {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (V : ValuationSubring F) :
    ∃ W : ValuationSubring L, ∀ x : F, f x ∈ W ↔ x ∈ V := by
  obtain ⟨W,mem,localMap⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  let h := (f.comp V.subtype).codRestrict W.toSubring mem
  refine ⟨W,fun x ↦ ⟨fun hx ↦ ?_,fun hx ↦ mem ⟨x,hx⟩⟩⟩
  by_contra absent
  have nz : x ≠ 0 := fun z ↦ absent (z ▸ V.zero_mem)
  let u : V := ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left absent⟩
  have unit : IsUnit (h u) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨f x,hx⟩,Subtype.ext ?_⟩
    change f x⁻¹ * f x = 1
    rw [← map_mul,inv_mul_cancel₀ nz,map_one]
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp ((isUnit_map_iff h u).mp unit)
  have e : x⁻¹ * y.val = 1 := congrArg Subtype.val hy
  have eqn : y.val = x := (eq_inv_of_mul_eq_one_right e).trans (inv_inv x)
  exact absent (eqn ▸ y.property)

private theorem comap_at_pole {K F : Type*} [Field K] [Field F] [Algebra K F] [DecidableEq (RatFunc K)]
    (v : Place K F) (e : RatFunc K →ₐ[K] F) (pole : e RatFunc.X ∉ v.toValuationSubring) :
    v.toValuationSubring.comap e.toRingHom = (RationalFunctionField.placeInfty K).toValuationSubring := by
  classical
  obtain ⟨w,hw⟩ := Place.exists_toValuationSubring_eq_comap_of_ne_top (K := K) e.toRingHom v
    (fun a ↦ by change e (algebraMap K (RatFunc K) a) ∈ _; rw [e.commutes]; exact v.algebraMap_mem' a)
    (fun top ↦ pole (show RatFunc.X ∈ v.toValuationSubring.comap e.toRingHom from top ▸ trivial))
  have neg : w.ord RatFunc.X < 0 := by
    by_contra! bound
    have mem := w.mem_toValuationSubring_of_ord_nonneg_alt RatFunc.X_ne_zero bound
    rw [hw] at mem
    exact pole mem
  exact hw.symm.trans (congrArg Place.toValuationSubring (RationalFunctionField.eq_placeInfty_of_ord_X_neg w neg))

/-- At any two poles of a transcendental function the valuation rings
restrict to the same subring of its rational function field. -/
theorem same_on_coordinate_at_poles {K F : Type*} [Field K] [Field F] [Algebra K F] (t : F)
    (trans : Transcendental K t) (v w : Place K F) (hv : v.ord t < 0) (hw : w.ord t < 0)
    (x : K⟮t⟯) : x.val ∈ v.toValuationSubring ↔ x.val ∈ w.toValuationSubring := by
  classical
  let iso := RatFunc.algEquivOfTranscendental t trans
  let e := K⟮t⟯.val.comp iso.toAlgHom
  have tval : e RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t trans
  have pole (u : Place K F) (h : u.ord t < 0) : e RatFunc.X ∉ u.toValuationSubring :=
    fun mem ↦ h.not_ge (u.ord_nonneg_of_mem (tval ▸ mem))
  have eqn := (comap_at_pole v e (pole v hv)).trans (comap_at_pole w e (pole w hw)).symm
  obtain ⟨y,rfl⟩ := iso.surjective x
  exact SetLike.ext_iff.mp eqn y

variable (N : ℕ) [NeZero N]
local notation "K" => AlgebraicClosure ℚ
local notation "F" => x1FunctionFieldBar N

/-- The geometric j-line maps onto the level-one fixed field in the full
tower with the same embedding of algebraic constants. -/
theorem geometric_jline_image :
    (IntermediateField.adjoin K ({geometricJ N} : Set F)).toSubfield.map (cuspExpansion N 1) = algebraicJField := by
  have constants : cuspExpansion N 1 '' Set.range (algebraMap K F) =
      Set.range (fun c : algebraicConstants ↦ (HahnSeries.C (c:ℂ) : PuiseuxAmbient)) := by
    ext x
    constructor
    · rintro ⟨_,⟨c,rfl⟩,rfl⟩
      exact ⟨_,(cuspExpansion_constant N 1 c).symm⟩
    · rintro ⟨c,rfl⟩
      refine ⟨_,⟨fourierConstantEquiv.symm c,rfl⟩,?_⟩
      rw [cuspExpansion_constant,fourierConstantEquiv.apply_symm_apply]
  rw [IntermediateField.adjoin_toSubfield,RingHom.map_field_closure,Set.image_union,
    constants,Set.image_singleton,cuspExpansion_j,algebraicJField]

end OggCES.J1.Cuspidal

