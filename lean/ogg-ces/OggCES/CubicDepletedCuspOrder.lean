import OggCES.CubicTrivialKernel
import OggCES.CubicInteriorOrders

/-! # The cusp order of a zero-pattern function with trivial translation character -/

noncomputable section
namespace OggCES.J0.CubicDescent
open CongruenceFourier CubicCharacter IntegralFourier TernaryUnits PadicDisc

theorem cusp_order_of_lower_cube {M : ℕ} (f : Functions (3*M)) (v : Functions M) (h : Functions (3*M))
    (eqn : f.toMul.val=degeneracy (by decide : 3≠0) (dvd_refl (3*M)) v.toMul.val*h.toMul.val^3) :
    (3:ℤ) ∣ cuspOrder f := by
  let rp : 0<3 := by decide
  let E := fieldEmbedding (3*M)
  let D := degeneracy rp.ne' (dvd_refl (3*M)) (M:=M)
  let a := D v.toMul.val
  have na : E a ≠ 0 := (map_ne_zero E).mpr ((map_ne_zero D).mpr v.toMul.ne_zero)
  have nh : E h.toMul.val ≠ 0 := (map_ne_zero E).mpr h.toMul.ne_zero
  have na' : (E a).val ≠ 0 := fun e ↦ na (Subtype.ext e)
  have nh' : (E h.toMul.val).val ≠ 0 := fun e ↦ nh (Subtype.ext e)
  have div : towerDivide rp (E a) = fieldEmbedding M v.toMul.val := divide_degeneracy rp _ _
  have shift := congrArg (fun x : tower ↦ x.val.order) div
  change (towerDivide rp (E a)).val.order = (fieldEmbedding M v.toMul.val).val.order at shift
  rw [divide_order rp _ na,embedding_order] at shift
  have e := congrArg (fun x : jField (3*M) ↦ (E x).val.order) eqn
  change (E f.toMul.val).val.order = (E (a*h.toMul.val^3)).val.order at e
  rw [map_mul,map_pow] at e
  change (E f.toMul.val).val.order = ((E a).val*(E h.toMul.val).val^3).order at e
  rw [HahnSeries.order_mul na' (pow_ne_zero _ nh'),HahnSeries.order_pow,nsmul_eq_mul] at e
  change (fieldEmbedding (3*M) f.toMul.val).val.order =
    (E a).val.order + ((3:ℕ):ℚ)*(fieldEmbedding (3*M) h.toMul.val).val.order at e
  rw [embedding_order,embedding_order] at e
  refine ⟨cuspOrder v+cuspOrder h,?_⟩
  have s : (E a).val.order = (cuspOrder v : ℚ)*3 := (div_eq_iff (by decide : (3:ℚ)≠0)).mp shift
  exact_mod_cast (show (cuspOrder f:ℚ) = 3*((cuspOrder v:ℚ)+(cuspOrder h:ℚ)) by rw [e,s]; ring)

private theorem eta_from_lower {M s : ℕ} (sp : 0<s) (ds : 3 ∣ s) (lev : s*3 ∣ 3*M) :
    ∃ v : jField M, v≠0 ∧ degeneracy (by decide : 3≠0) (dvd_refl (3*M)) v = dilatedEtaCube sp lev := by
  obtain ⟨k,rfl⟩ := ds
  have kp : 0<k := Nat.pos_of_mul_pos_left sp
  have dk : k*3 ∣ M := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by simpa [Nat.mul_assoc] using lev)
  refine ⟨dilatedEtaCube kp dk,?_,?_⟩
  · apply (map_ne_zero (fieldEmbedding M)).mp
    rw [embedding_dilatedEtaCube]
    exact pow_ne_zero _ ((map_ne_zero _).mpr etaGenerator_ne_zero)
  · apply Subtype.ext
    exact substitute_mul 3 k (by decide) kp.ne' etaCubeThree.val

/-- This is the cusp-order implication used for the depleted norm in
the proof of D3. The two hypotheses force the remaining K9 eta factor
to come from the lower level under z ↦ 3z. -/
theorem cusp_order_of_trivial_kernel {M : ℕ} (mp : 0<M) (three : 3 ∣ M) (f : Functions (3*M))
    (allowed : LargePrime.Allowed (FourierDivisor.openDivisor (Nat.mul_pos (by decide : 0<3) mp).ne') 3 f)
    (zero : rationalFourierPattern 3 (3*M) f = 0)
    (trivial : IsTranslationCharacter M (ParabolicNorm.dividedUnit (by decide : 0<3) f).val 1) :
    (3:ℤ) ∣ cuspOrder f := by
  let rp : 0<3 := by decide
  let np := Nat.mul_pos rp mp
  have nine : 9 ∣ 3*M := Nat.mul_dvd_mul_left 3 three
  obtain ⟨k,c,h,nc,nh,fac⟩ := zero_pattern_trivial_kernel mp three f allowed zero trivial
  obtain ⟨_,ds,_,_⟩ := level_decomposition np nine
  obtain ⟨v,nv,hv⟩ := eta_from_lower (cubicDilation_pos (3*M)) ds (cubicDilation_level np nine)
  let g : jField M := (c:jField M)*v^k.val
  let G : Functions M := Additive.ofMul (Units.mk0 g (mul_ne_zero (by exact_mod_cast nc) (pow_ne_zero _ nv)))
  let H : Functions (3*M) := Additive.ofMul (Units.mk0 h nh)
  apply cusp_order_of_lower_cube f G H
  change f.toMul.val = degeneracy rp.ne' (dvd_refl (3*M)) ((c:jField M)*v^k.val)*h^3
  rw [map_mul,map_pow,map_ratCast,hv]
  exact fac

end OggCES.J0.CubicDescent
