import OggCES.CDTOddRadicalCriterion

/-! The radical criterion for actual weak modular forms, with the power
and its weight retained throughout the Fourier-coefficient reduction. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.TraceCongruence J0.CongruenceFourier UpperHalfPlane Function Filter PowerSeries
  ModularForm CongruenceSubgroup
open scoped MatrixGroups Topology Manifold
set_option maxHeartbeats 1600000

def RadicalCDTAt (ℓ : ℕ) (k : ℤ) : Prop :=
  ∀ (Γ : Subgroup SL(2,ℤ)), Γ.FiniteIndex → ∀ (w : SL(2,ℤ) → ℕ),
    (∀ g,0<w g) → ∀ (f : ℍ → ℂ), f∈weakForms Γ k w → ∀ (h : ℕ), 0<h →
    ∀ a : ℕ → ℤ, Expansion h (fun n ↦ (a n : ℂ)) f →
      f^ℓ ∈ congruence ((ℓ:ℤ)*k) → f ∈ congruence k

theorem radicalCDTAt_zero {ℓ : ℕ}
    (crit : ∀ (n : ℕ), 0<n → ∀ f : BoundedForm (2*n),
      Gamma (2*n) ≤ stabilizer (f.f^ℓ) → f.f∈congruence 0) : RadicalCDTAt ℓ 0 := by
  intro Γ fi w hw f hf h hh a ex radical
  obtain ⟨m,hm,inv⟩ := radical
  let N := cuspWidth Γ * h * m
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos (width_pos Γ) hh) hm
  let A : BoundedForm (2*N) := {
    group := Γ, finite := fi, width := (dvd_mul_right _ _).trans ((dvd_mul_right _ m).trans (dvd_mul_left _ 2))
    cusp := w,positive := hw,f := f,modular := hf,h := ⟨h,hh⟩,d := 1,b := 0,series := mk a
    divides := (dvd_mul_left _ _).trans ((dvd_mul_right _ m).trans (dvd_mul_left _ 2))
    sums := fun z ↦ by
      simp only [coeff_mk,PNat.val_ofNat,Nat.cast_one,neg_zero,zpow_zero,one_mul]
      convert ex z using 2
      rfl }
  apply crit N hn A
  intro g hg z
  have hmg := gamma_anti ((dvd_mul_left _ _).trans (dvd_mul_left N 2)) hg
  simpa only [mul_zero,SL_slash_apply,neg_zero,zpow_zero,mul_one] using congrFun (inv g hmg) z

theorem power_congruence {k : ℤ} {f : ℍ → ℂ} (hf : f∈congruence k) (n : ℕ) :
    f^n ∈ congruence ((n:ℤ)*k) := by
  obtain ⟨m,hm,inv⟩ := hf
  exact ⟨m,hm,fun g hg ↦ by rw [pow_slash_SL2,inv g hg]⟩

theorem mul_congruence {k l : ℤ} {f d : ℍ → ℂ} (hf : f∈congruence k) (hd : d∈congruence l) :
    f*d ∈ congruence (k+l) := by
  obtain ⟨m,hm,inv⟩ := hf
  obtain ⟨n,hn,fix⟩ := hd
  exact ⟨m*n,Nat.mul_pos hm hn,fun g hg ↦ by
    rw [mul_slash_SL2,inv g (gamma_anti (dvd_mul_right _ _) hg),fix g (gamma_anti (dvd_mul_left _ _) hg)]⟩

theorem radicalCDTAt_shift_twelve {ℓ : ℕ} (k t : ℤ) (hcdt : RadicalCDTAt ℓ (k+12*t)) :
    RadicalCDTAt ℓ k := by
  intro Γ fi w hw f hf h hh a ex rad
  obtain ⟨H,v,hH,hv,form⟩ := EtaWeight.weak (12*t)
  let := fi
  let := hH
  let D := EtaWeight.factor (12*t)
  have prod := EtaWeight.weak_mul hw hv hf form
  let b := fun n ↦ (EtaWeight.atWidth (12*t) h hh).coeff n
  have exD : Expansion h (fun n ↦ (b n : ℂ)) D := EtaWeight.expansion (12*t) h hh
  have both := RationalTranslation.expansion_mul (Int.castRingHom ℂ) a b ex exD
  have power : (f*D)^ℓ ∈ congruence ((ℓ:ℤ)*(k+12*t)) := by
    rw [mul_pow,mul_add]
    exact mul_congruence rad (power_congruence (eta_multiple_twelve t) ℓ)
  obtain ⟨m,hm,inv⟩ := hcdt _ (inferInstance : (Γ ⊓ H).FiniteIndex) _
    (fun g ↦ Nat.mul_pos (hw g) (hv g)) _ prod h hh _ both power
  obtain ⟨n,hn,fix⟩ := eta_multiple_twelve t
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  intro g hg
  have eqn := inv g (gamma_anti (dvd_mul_right m n) hg)
  rw [mul_slash_SL2, fix g (gamma_anti (dvd_mul_left n m) hg)] at eqn
  funext z
  exact mul_right_cancel₀ (EtaWeight.nonzero (12*t) z) (congrFun eqn z)

theorem radicalCDTAt_multiple_twelve {ℓ : ℕ} (zero : RadicalCDTAt ℓ 0) (t : ℤ) :
    RadicalCDTAt ℓ (12*t) := radicalCDTAt_shift_twelve _ (-t) (by simpa using zero)

end OggCES.CDT.WeakFields
