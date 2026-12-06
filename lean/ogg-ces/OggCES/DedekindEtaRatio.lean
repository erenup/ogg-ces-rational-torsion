import OggCES.DyadicDedekindDilation
import OggCES.OddGammaZeroLowerEntries
import OggCES.CDTIharaAmalgam
import Theorems.Thm_ModularForm_eta_specialLinearGroup_smul

/-! # Exact eta-ratio transformation under dilation -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup ModularGroup ModularForm UpperHalfPlane CubicCharacter Matrix
open scoped MatrixGroups

def etaRatio (t : ℕ) (z : ℍ) : ℂ := eta z / eta ((t:ℂ)*z)

/-- The common square-root automorphy factors cancel, leaving the difference
of the two Dedekind phases and the actual lower entry divided by t. -/
theorem eta_ratio_positive_phase {t : ℕ} (tp : 0<t) {g : SL(2,ℤ)} (hg : g∈Gamma0 t)
    (pos : 0 < (g 1 0:ℤ)) (z : ℍ) :
    ∃ c : ℕ, 0<c ∧ (g 1 0:ℤ) = (t:ℤ)*c ∧
      etaRatio t (g • z) = Complex.exp (Real.pi*Complex.I/12 *
        (dilationPhase t c (g 0 0) (g 1 1):ℂ)) * etaRatio t z := by
  obtain ⟨h,⟨_,rel⟩,_⟩ := dilation_existsUnique (M:=1) tp g (by simpa using hg)
  have ph : 0 < (h 1 0:ℤ) := by
    have prod : 0 < (t:ℤ)*(h 1 0:ℤ) := rel.2.2.1 ▸ pos
    exact pos_of_mul_pos_right prod (by positivity)
  let c := (h 1 0:ℤ).toNat
  have cv : (c:ℤ) = h 1 0 := Int.toNat_of_nonneg ph.le
  have cit : (g 1 0:ℤ) = (t:ℤ)*c := by rw [cv,rel.2.2.1]
  have gn : (g 1 0:ℤ).toNat = t*c := by rw [cit,← Nat.cast_mul,Int.toNat_natCast]
  let w := dilatePoint t tp z
  let s : ℂ := Complex.sqrt (-Complex.I*((g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ)))
  let A : ℚ := ((g 0 0 + g 1 1:ℤ):ℚ) / ((t*c:ℕ):ℚ) - 12*dedekindSum (g 1 1) (t*c)
  let B : ℚ := ((g 0 0 + g 1 1:ℤ):ℚ) / (c:ℚ) - 12*dedekindSum (g 1 1) c
  let e : ℂ := Real.pi*Complex.I/12
  have num : eta ((g • z : ℍ):ℂ) = Complex.exp (e*(A:ℂ))*s*eta z := by
    simpa only [gn] using eta_specialLinearGroup_smul g pos z
  have den : (h 1 0:ℂ)*(w:ℂ)+(h 1 1:ℂ) = (g 1 0:ℂ)*(z:ℂ)+(g 1 1:ℂ) := by
    change (h 1 0:ℂ)*((t:ℂ)*z)+(h 1 1:ℂ) = _
    rw [rel.2.2.1,rel.2.2.2]
    push_cast
    ring
  have low : eta ((t:ℂ)*(g • z:ℍ)) = Complex.exp (e*(B:ℂ))*s*eta ((t:ℂ)*z) := by
    have m := eta_specialLinearGroup_smul h ph w
    rw [show h • w = dilatePoint t tp (g • z) from (CDT.Ihara.dilation_smul tp rel z).symm] at m
    rw [den,rel.1,rel.2.2.2] at m
    exact m
  have sn : s ≠ 0 := fun hs ↦ eta_ne_zero (g • z).im_pos (by rw [num,hs]; ring)
  refine ⟨c,by omega,cit,?_⟩
  change eta _/eta _ = Complex.exp (e*((A-B:ℚ):ℂ)) * (eta _/eta _)
  have ep : Complex.exp (e*((A-B:ℚ):ℂ)) = Complex.exp (e*(A:ℂ))/Complex.exp (e*(B:ℂ)) := by
    rw [Rat.cast_sub A B,mul_sub,Complex.exp_sub]
  rw [num,low,ep,mul_div_mul_comm,mul_div_mul_comm,div_self sn,mul_one]

/-- For odd t it suffices to check the Dedekind congruence at odd positive
lower entries in order to get invariance on every matrix in Γ₀(t). -/
theorem eta_ratio_invariant_of_phase {t : ℕ} (tp : 0<t) (odd : Odd t) (m : ℕ)
    (phase : ∀ c : ℕ, 0<c → Odd c → ∀ a b d : ℤ, a*d-b*((t*c:ℕ):ℤ)=1 →
      ∃ k : ℤ, (m:ℚ)*dilationPhase t c a d = 24*k)
    {g : SL(2,ℤ)} (hg : g∈Gamma0 t) (z : ℍ) :
    etaRatio t (g • z)^m = etaRatio t z^m := by
  let P := fun g : Gamma0 t ↦ ∀ w : ℍ, etaRatio t (g.val • w)^m = etaRatio t w^m
  apply odd_lower_entry_test odd P _ _ ⟨g,hg⟩ z
  · intro u v hu huv w
    exact (hu (v.val • w)).symm.trans (by simpa only [Subgroup.coe_mul,mul_smul] using huv w)
  · have positive (u : Gamma0 t) (pos : 0 < (u.val 1 0:ℤ)) (lo : Odd (u.val 1 0)) : P u := by
      intro w
      obtain ⟨c,cp,cc,ratio⟩ := eta_ratio_positive_phase tp u.property pos w
      have oc : Odd c := by
        rw [cc,Int.odd_mul] at lo
        exact_mod_cast lo.2
      have det := (det_fin_two u.val.val).symm.trans u.val.property
      rw [cc] at det
      obtain ⟨k,hk⟩ := phase c cp oc (u.val 0 0) (u.val 0 1) (u.val 1 1) (by simpa using det)
      have hc : (m:ℂ)*(dilationPhase t c (u.val 0 0) (u.val 1 1):ℂ)=24*(k:ℂ) := by exact_mod_cast hk
      rw [ratio,mul_pow,← Complex.exp_nat_mul]
      have exp : Complex.exp ((m:ℂ)*(Real.pi*Complex.I/12*(dilationPhase t c (u.val 0 0) (u.val 1 1):ℂ)))=1 := by
        apply Complex.exp_eq_one_iff.mpr
        refine ⟨k,?_⟩
        linear_combination (Real.pi*Complex.I/12)*hc
      rw [exp,one_mul]
    intro u lo
    by_cases pos : 0 < (u.val 1 0:ℤ)
    · exact positive u pos lo
    have nz : (u.val 1 0:ℤ) ≠ 0 := fun hz ↦ (by decide : ¬Odd (0:ℤ)) (hz ▸ lo)
    have neg : -u.val ∈ Gamma0 t := by
      have um := Gamma0_mem.mp u.property
      rw [Gamma0_mem]
      simp [um]
    let v : Gamma0 t := ⟨-u.val,neg⟩
    have ent : (v.val 1 0:ℤ) = -u.val 1 0 := rfl
    have fix := positive v (by rw [ent]; omega) (ent ▸ lo.neg)
    intro w
    simpa only [v,SL_neg_smul] using fix w

end OggCES.J0.DyadicCharacter

