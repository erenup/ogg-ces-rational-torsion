import OggCES.EtaWeightDescent

/-! Changing integral weights in the integer-coefficient unbounded denominators problem. -/

section
noncomputable section
namespace OggCES.J0.TraceCongruence

open UpperHalfPlane Function ModularForm CongruenceSubgroup PowerSeries
open scoped MatrixGroups

/-- The integer-coefficient CDT assertion restricted to weight k. -/
def IntegerCDTAt (k : ℤ) : Prop :=
  ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (w : SL(2,ℤ) → ℕ),
    (∀ g, 0 < w g) → ∀ (f : ℍ → ℂ), f ∈ weakForms Γ k w → ∀ (h : ℕ), 0 < h →
    ∀ a : ℕ → ℤ, Expansion h (fun n ↦ (a n : ℂ)) f → f ∈ congruence k

/-- The weight-shifting integral unit is fixed at the specified level two. -/
theorem eta_multiple_twelve_fixed (t : ℤ) (g : SL(2,ℤ)) (hg : g ∈ Gamma 2) :
    EtaWeight.factor (12*t) ∣[12*t] g = EtaWeight.factor (12*t) := by
  let d := (EtaWeight.factor 1)^ (12 : ℕ)
  have eqn : EtaWeight.factor (12*t) = d^t := by
    rw [EtaWeight.factor_power, zpow_mul]
    rfl
  have fix : d ∣[(12:ℤ)] g = d := by
    change ((EtaWeight.factor 1)^(12:ℕ)) ∣[((12:ℕ):ℤ)*1] g = _
    rw [pow_slash_SL2]
    exact EtaWeight.twelve_fixed g (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1)
  rw [eqn, mul_comm (12:ℤ) t, zpow_slash_SL2,fix]

theorem eta_multiple_twelve (t : ℤ) : EtaWeight.factor (12*t) ∈ congruence (12*t) :=
  ⟨2,by decide,eta_multiple_twelve_fixed t⟩

theorem integerCDTAt_shift_twelve (k t : ℤ) (hcdt : IntegerCDTAt (k+12*t)) : IntegerCDTAt k := by
  intro Γ fi w hw f hf h hh a ex
  obtain ⟨H,v,hH,hv,form⟩ := EtaWeight.weak (12*t)
  let := fi
  let := hH
  let D := EtaWeight.factor (12*t)
  have prod := EtaWeight.weak_mul hw hv hf form
  let b := fun n ↦ (EtaWeight.atWidth (12*t) h hh).coeff n
  have exD : Expansion h (fun n ↦ (b n : ℂ)) D := EtaWeight.expansion (12*t) h hh
  have both := RationalTranslation.expansion_mul (Int.castRingHom ℂ) a b ex exD
  obtain ⟨m,hm,inv⟩ := hcdt _ (inferInstance : (Γ ⊓ H).FiniteIndex) _
    (fun g ↦ Nat.mul_pos (hw g) (hv g)) _ prod h hh _ both
  obtain ⟨n,hn,fix⟩ := eta_multiple_twelve t
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  intro g hg
  have eqn := inv g (gamma_anti (dvd_mul_right m n) hg)
  rw [mul_slash_SL2, fix g (gamma_anti (dvd_mul_left n m) hg)] at eqn
  funext z
  exact mul_right_cancel₀ (EtaWeight.nonzero (12*t) z) (congrFun eqn z)

/-- Only twelve nonnegative weights suffice even for the signed, weakly modular form of CDT. -/
theorem integerCDT_iff_twelve_weights :
    IntegerCDT ↔ ∀ k : ℤ, 0 ≤ k → k < 12 → IntegerCDTAt k := by
  constructor
  · intro cdt k _ _ Γ fi
    exact cdt Γ fi k
  · intro finite Γ fi k
    let t := -(k / 12)
    have id : k+12*t = k%12 := by dsimp [t]; omega
    have small := finite (k%12) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    exact integerCDTAt_shift_twelve k t (id ▸ small) Γ fi

end OggCES.J0.TraceCongruence
