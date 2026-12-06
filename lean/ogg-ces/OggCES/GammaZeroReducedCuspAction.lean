import OggCES.GammaZeroCuspSlotConjugation
import OggCES.GammaZeroCuspidalOrbitAverage

/-! # The modulus needed for the arithmetic Galois action on the cusps of X₀(N) -/

noncomputable section
namespace ModularCurve.Cuspidal
open AlgebraicCurve
open P2MW.S_ModularCurve_card_poles_jqModC_modularFunctionFieldFullC_eq_cuspCount.CuspCountModC
open OggCES.J0 OggCES.J0.CongruenceFourier
open OggCES.J1.Cuspidal (cuspDeterminant fourierConstantEquiv fourierConjugate)

private theorem slot_action_eq {K : Type*} [Field K] [IsAlgClosed K] (N : ℕ) [NeZero N] [NeZero (N : K)]
    {A : IntermediateField K (LaurentSeries K)} (fieldEq : A = modularFunctionFieldFullC K N)
    (j last : A) (js : j.val = jqModC K) (ls : last.val = jqNModC K N)
    (g h : SemilinearAut K A) (gj : g • j = j) (gl : g • last = last) (hj : h • j = j) (hl : h • last = last)
    (ζ : Kˣ) (prim : IsPrimitiveRoot (ζ : K) N) {s t : ℕ}
    (gr : Units.map (SemilinearAut.baseAut g).toMonoidHom ζ = ζ^s)
    (hr : Units.map (SemilinearAut.baseAut h).toMonoidHom ζ = ζ^t)
    (agree : ∀ a : ℕ, a ∣ N → s ≡ t [MOD Nat.gcd a (N/a)])
    (v : Place K A) (pole : v.ord j < 0) : g • v = h • v := by
  subst A
  obtain rfl : j = jF K N := Subtype.ext js
  obtain rfl : last = jNF K N := Subtype.ext ls
  obtain ⟨a, b, div, _, slot⟩ := exists_slotAt_of_ord_neg K N ζ prim pole
  have one := cusp_slot_conjugate K N g gj gl ζ s gr slot
  have two := cusp_slot_conjugate K N h hj hl ζ t hr slot
  exact (slotAt_eq_iff K N ζ prim div div one two).mpr ⟨rfl, (agree a div).mul_right b⟩

private theorem residue_congruent {N R : ℕ} [NeZero N] (div : R ∣ N) (u v : (ZMod N)ˣ)
    (same : ZMod.unitsMap div u = ZMod.unitsMap div v) : u.val.val ≡ v.val.val [MOD R] := by
  have cast (w : (ZMod N)ˣ) : ((w.val.val : ℕ) : ZMod R) = (ZMod.unitsMap div w).val := by
    change _ = (ZMod.castHom div (ZMod R)) w.val
    calc
      _ = (ZMod.castHom div (ZMod R)) ((w.val.val : ℕ) : ZMod N) := (map_natCast _ _).symm
      _ = _ := congrArg _ (ZMod.natCast_zmod_val _)
  exact (ZMod.natCast_eq_natCast_iff ..).mp ((cast u).trans ((congrArg Units.val same).trans (cast v).symm))

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "G" => arithmeticGalois (modularFunctionFieldFull N)
local notation "χ" => cuspDeterminant N

private theorem last_series : (CharPModel.jNBar N).val = jqNModC C N := by
  change coeffMap (algebraMap ℚ C) (qExpand ℚ N jq) = _
  rw [coeffSemilinearAut.coeffMap_qExpand, ← jqModC_rat, coeffSemilinearAut.coeffMap_jqModC]
  rfl

private theorem fixed_pair (σ : Gal(C/ℚ)) :
    G σ • CharPModel.jBar N = CharPModel.jBar N ∧ G σ • CharPModel.jNBar N = CharPModel.jNBar N := by
  constructor <;> apply Subtype.ext <;> rw [coe_arithmeticGalois_smul]
  · rw [jBar_series, coeffSemilinearAut.coeffMap_jqModC]
  · rw [last_series, coeffSemilinearAut.coeffMap_jqNModC]

private theorem cusp_root :
    ∃ ζ : Cˣ, IsPrimitiveRoot (ζ : C) N ∧ ∀ σ : Gal(C/ℚ),
      Units.map σ.toRingEquiv.toMonoidHom ζ = ζ ^ (χ σ).val.val := by
  let n : ℕ+ := ⟨N, NeZero.pos N⟩
  let z := fourierConstantEquiv.symm (algebraicPhase n)
  have primitive : IsPrimitiveRoot z N :=
    (algebraicPhase_primitive n).map_of_injective (f := fourierConstantEquiv.symm.toRingHom) fourierConstantEquiv.symm.injective
  let ζ := (primitive.isUnit (NeZero.ne N)).unit
  have val : (ζ : C) = z := IsUnit.unit_spec _
  refine ⟨ζ, val ▸ primitive, fun σ => ?_⟩
  apply Units.ext
  change σ (ζ : C) = (ζ : C) ^ (χ σ).val.val
  rw [val]
  apply fourierConstantEquiv.injective
  rw [map_pow, show fourierConstantEquiv z = algebraicPhase n from fourierConstantEquiv.apply_symm_apply _]
  exact ((algebraicPhase_primitive n).autToPow_spec ℚ (fourierConjugate σ)).symm

/-- If R contains every gcd(a,N/a), the arithmetic Galois action on the
actual geometric cusps of X₀(N) already factors through (ℤ/R)ˣ. -/
theorem pole_action_eq_of_reduced_determinant {R : ℕ} (div : R ∣ N)
    (covers : ∀ a : ℕ, a ∣ N → Nat.gcd a (N/a) ∣ R)
    {σ τ : Gal(C/ℚ)} (same : ZMod.unitsMap div (χ σ) = ZMod.unitsMap div (χ τ))
    (v : Place C E) (pole : v.ord (CharPModel.jBar N) < 0) : G σ • v = G τ • v := by
  obtain ⟨ζ, prim, root⟩ := cusp_root N
  have residues := residue_congruent div _ _ same
  apply slot_action_eq N (laurentBaseChange_modularFunctionFieldFull_eq_modularFunctionFieldFullC C N)
    (CharPModel.jBar N) (CharPModel.jNBar N) (jBar_series N) (last_series N) (G σ) (G τ)
    (fixed_pair N σ).1 (fixed_pair N σ).2 (fixed_pair N τ).1 (fixed_pair N τ).2 ζ prim (root σ) (root τ) _ v pole
  intro a ha
  exact Nat.modEq_of_dvd ((Int.natCast_dvd_natCast.mpr (covers a ha)).trans residues.dvd)

end ModularCurve.Cuspidal
