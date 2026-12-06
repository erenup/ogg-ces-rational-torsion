import OggCES.HeckeRationalExpression
import OggCES.BadHeckeCosets

/-! On the dilation projection the translated sheets are evaluated at
(z+j)/r, producing genuine meromorphic embeddings. -/

section
noncomputable section

namespace OggCES.J0.BadHecke

open Matrix UpperHalfPlane CongruenceSubgroup Function GoodHecke Filter HeckeBranches
open scoped MatrixGroups Topology

variable {N r : ℕ} [Fact r.Prime] (bad : r ∣ N)

abbrev dividedCosets (N r : ℕ) := Gamma0 N ⧸ (descentSubgroup N r).subgroupOf (Gamma0 N)

def translate (N : ℕ) (j : ZMod r) : group N :=
  let a : SL(2,ℤ) := ⟨!![1,(j.val:ℤ);0,1],by simp⟩
  ⟨a,GoodHecke.lower_iff.mpr (dvd_zero _)⟩

def dividedCoset (a : group N) : dividedCosets N r := QuotientGroup.mk a⁻¹

theorem translate_coset (a : group N) (j : ZMod r) :
    dividedCoset (r := r) a = dividedCoset (translate N j) ↔ (a.val 0 1 : ZMod r) = a.val 0 0 * j := by
  rw [dividedCoset,dividedCoset,QuotientGroup.eq,inv_inv]
  change (a.val * (translate N j).val⁻¹) ∈ descentSubgroup N r ↔ _
  change (_ ∧ (((a.val.val * (translate N j).val⁻¹.val) 0 1 : ℤ) : ZMod r) = 0) ↔ _
  rw [and_iff_right ((Gamma0 N).mul_mem a.property ((Gamma0 N).inv_mem (translate N j).property)),
    (Matrix.two_mul_expl _ _).2.1,Matrix.SpecialLinearGroup.SL2_inv_expl]
  change ((a.val 0 0 * -(j.val : ℤ) + a.val 0 1 * 1 : ℤ) : ZMod r) = 0 ↔ _
  push_cast
  rw [ZMod.natCast_zmod_val]
  constructor <;> intro e <;> linear_combination e

include bad in
theorem top_corner (a : group N) : (a.val 0 0 : ZMod r) ≠ 0 := by
  obtain ⟨k,hk⟩ := GoodHecke.lower_iff.mp a.property
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  have det := a.val.property
  rw [Matrix.det_fin_two,hk] at det
  have d := congrArg (Int.castRingHom (ZMod r)) det
  simp only [map_sub,map_mul,Int.coe_castRingHom,Int.cast_natCast,hn0,zero_mul,mul_zero,sub_zero,Int.cast_one] at d
  exact left_ne_zero_of_mul_eq_one d

include bad in
def dividedRepresentatives : ZMod r ≃ dividedCosets N r :=
  Equiv.ofBijective (fun j ↦ dividedCoset (translate N j)) ⟨by
    intro i j eq
    have e := (translate_coset (translate N i) j).mp eq
    change ((i.val : ℤ) : ZMod r) = ((1 : ℤ) : ZMod r)*j at e
    simpa using e,by
    intro q
    induction q using QuotientGroup.induction_on with
    | _ g =>
      let a := g⁻¹
      let j := (a.val 0 1 : ZMod r)/a.val 0 0
      have e := (translate_coset a j).mpr (mul_div_cancel₀ _ (top_corner bad a)).symm
      exact ⟨j,e.symm.trans (by simp [a,dividedCoset])⟩⟩

theorem parameter_tendsto (z : ℂ) (φ : ℂ → ℂ) (analytic : AnalyticAt ℂ φ z) (inj : Injective φ) :
    Tendsto φ (𝓝[≠] z) (𝓝[≠] (φ z)) :=
  tendsto_nhdsWithin_iff.mpr ⟨analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    Filter.mem_of_superset self_mem_nhdsWithin (fun _ ne e ↦ ne (inj e))⟩

/-- Pullback of meromorphic germs under a holomorphic injective change of
the complex parameter. -/
def changeParameter (z : ℂ) (φ : ℂ → ℂ) (analytic : AnalyticAt ℂ φ z) (inj : Injective φ) :
    DiscCenter.germs (φ z) →+* DiscCenter.germs z :=
  let tends : Tendsto φ (𝓝[≠] z) (𝓝[≠] (φ z)) :=
    parameter_tendsto z φ analytic inj
  let f : Germ (𝓝[≠] (φ z)) ℂ →+* Germ (𝓝[≠] z) ℂ :=
    { toFun := fun x ↦ x.compTendsto φ tends
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun a b ↦ Germ.inductionOn₂ a b (fun _ _ ↦ rfl)
      map_mul' := fun a b ↦ Germ.inductionOn₂ a b (fun _ _ ↦ rfl) }
  (f.comp (DiscCenter.germs (φ z)).subtype).codRestrict _ fun a ↦ by
    obtain ⟨F,mer,h⟩ := a.property
    exact ⟨F ∘ φ,mer.comp_analyticAt analytic,congrArg (fun x ↦ f x) h⟩

def shift (j : ZMod r) (w : ℂ) : ℂ := (w + j.val) / r

theorem shift_inj (j : ZMod r) : Injective (shift j) := by
  intro x y e
  have nr : (r : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).ne_zero
  exact add_right_cancel (div_left_inj' nr |>.mp e)

variable (hn : 0 < N) (z : ℍ)

local notation "hb" => (level_pos r hn)

def dividedBranch (j : ZMod r) : GlobalTate.field ℚ (r*N) (hb).ne' →+* DiscCenter.germs (z:ℂ) :=
  let source := divided r (Fact.out : r.Prime).pos j.val z
  (changeParameter (z:ℂ) (shift j) (by unfold shift; fun_prop) (shift_inj j)).comp (rational hb source 1)

theorem dividedBranch_value (j : ZMod r) (x : GlobalTate.field ℚ (r*N) (hb).ne') (f : ℍ → ℂ)
    (h : (rational hb (divided r (Fact.out : r.Prime).pos j.val z) 1 x).val =
      ((f ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] ((divided r (Fact.out : r.Prime).pos j.val z : ℍ) : ℂ)) ℂ)) :
    (dividedBranch hn z j x).val =
      ((fun w : ℂ ↦ f (divided r (Fact.out : r.Prime).pos j.val (ofComplex w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
  change (rational hb _ 1 x).val.compTendsto (shift j) (parameter_tendsto _ _ (by unfold shift; fun_prop) (shift_inj j)) = _
  rw [h]
  change ((fun w : ℂ ↦ f (ofComplex (shift j w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) = _
  apply Germ.coe_eq.mpr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with w hw
  have pos : 0 < w.im := hw
  change f (ofComplex (shift j w)) = _
  apply congrArg f
  apply UpperHalfPlane.ext
  have eq : shift j w = ((divided r (Fact.out : r.Prime).pos j.val (ofComplex w) : ℍ) : ℂ) := by
    change (w+j.val)/r = (((ofComplex w : ℍ) : ℂ) + j.val)/r
    rw [ofComplex_apply_of_im_pos pos]
  rw [eq,ofComplex_apply]

theorem dividedBranch_injective : Injective (dividedBranch hn z (r := r)) := by
  intro i j eq
  have val := congrArg (fun φ : GlobalTate.field ℚ (r*N) (hb).ne' →+* DiscCenter.germs (z:ℂ) ↦ (φ (first hb)).val) eq
  have rep (t : ZMod r) := dividedBranch_value hn z t (first hb) analyticJ
    (first_germ hb (divided r (Fact.out : r.Prime).pos t.val z) 1)
  rw [rep i,rep j] at val
  let cop : r.Coprime 1 := Nat.coprime_one_right r
  have inj := HeckeBranches.branch_injective (one_pos : 0 < (1:ℕ)) z cop
  apply Option.some_injective
  apply inj
  apply field_ext (level_pos r (one_pos : 0 < (1:ℕ)))
  · apply Subtype.ext
    unfold branch
    rw [first_germ,first_germ]
  · apply Subtype.ext
    have germ (t : ZMod r) :
        (branch (one_pos : 0 < (1:ℕ)) z cop (some t) (second (level_pos r one_pos))).val =
          ((fun w : ℂ ↦ analyticJ (divided r (Fact.out : r.Prime).pos t.val (ofComplex w))) : Germ (𝓝[≠] (z:ℂ)) ℂ) := by
      unfold branch
      rw [second_germ]
      apply congrArg (fun f : ℂ → ℂ ↦ (f : Germ (𝓝[≠] (z:ℂ)) ℂ))
      funext w
      simp only [Nat.mul_one]
      exact GoodHecke.translated_term cop t _ analyticJ (fun a _ v ↦ analyticJ_invariant a v)
    exact (germ i).trans (val.trans (germ j).symm)

end OggCES.J0.BadHecke
