import OggCES.DedekindEtaRatio
import OggCES.OddSquareEtaPhase
import OggCES.DyadicEtaNinePattern
import OggCES.CubicEtaCuspOrder

/-! # Rational eta units realising the odd prime-square depletion pattern -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceSubgroup ModularForm UpperHalfPlane IntegralFourier FourierDivisor
  PadicDisc CubicDescent TernaryUnits
open scoped MatrixGroups

/-- An invariant integral power of the eta ratio on Γ₀(t) gives a rational
modular unit at every multiple of t. Its cusp order and normalized Euler
exponents are determined by the two exponents of the eta product. -/
theorem lift_eta_pair {N t m : ℕ} (np : 0<N) (level : t∣N) (exponent : m∣24)
    (b : ℤ) (order : (1-(t:ℤ))*(m:ℤ)=24*b)
    (fixed : ∀ g ∈ Gamma0 t, ∀ z : ℍ, etaRatio t (g • z)^m=etaRatio t z^m) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (fun z ↦ etaRatio t z^m) ∧
      openDivisor np.ne' f = 0 ∧ cuspOrder f = b ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), rationalFourierPattern ℓ N f n = if t∣n then 0 else (m:ZMod ℓ) := by
  let r := fun d ↦ (m:ℤ)*pair 1 t d
  have one := Nat.mem_divisors.mpr ⟨one_dvd N,np.ne'⟩
  have top := Nat.mem_divisors.mpr ⟨level,np.ne'⟩
  have shape (z : ℍ) : etaProduct N r z = etaRatio t z^m := by
    simpa only [r,etaRatio,Nat.cast_one,one_mul,zpow_natCast] using pair_product one top (m:ℤ) z
  have inv (g : SL(2,ℤ)) (hg : g∈Gamma0 N) (z : ℍ) : etaProduct N r (g • z)=etaProduct N r z := by
    have lower := GoodHecke.lower_iff.mpr ((Int.natCast_dvd_natCast.mpr level).trans (GoodHecke.lower_iff.mp hg))
    rw [shape,shape,fixed g lower]
  obtain ⟨k,hk⟩ := exponent
  have kp : 0<k := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
  have power : (etaProduct N r)^k = etaProduct N (fun d ↦ 24*pair 1 t d) := by
    funext z
    rw [Pi.pow_apply,shape,← pow_mul,← hk,pair_product one top 24]
    simp [etaRatio]
  have mer (g : SL(2,ℤ)) : MeromorphicAt (cuspGerm N (etaProduct N r) g) 0 := by
    apply cusp_of_power np kp (etaProduct_holomorphic N r) inv g
    rw [power]
    exact (etaProduct_order_at_gammaZero_cusp N np g _ (pair_sum one top)).1
  have ord : ∑ d ∈ N.divisors, (d:ℤ)*r d = 24*b := (weighted_pair one top (fun d ↦ (d:ℤ)) (m:ℤ)).trans order
  obtain ⟨f,rep,dv,co⟩ := eta_unit_with_order np r b ord inv mer
  refine ⟨f,(funext shape) ▸ rep,dv,co,?_⟩
  intro ℓ _ n
  cases n with
  | zero => simp; rfl
  | succ n =>
    rw [eta_pattern_of_rational_representative ℓ np r b ord f rep inv (n+1) (Nat.succ_pos n),
      show etaExponent N r (n+1) = _ from pair_euler one top (m:ℤ) (n+1)]
    by_cases h : t∣n+1 <;> simp [h]

private theorem eight_dvd_one_sub_square {r : ℕ} (odd : Odd r) : (8:ℤ) ∣ 1-(r:ℤ)^2 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp (by push_cast; rw [odd_square_mod_eight odd,sub_self])

/-- At every multiple of an odd square, the cube of η(z)/η(r²z) is a
unit over ℚ and its binary Euler exponents are exactly [r² ∤ n]. -/
theorem odd_square_eta_cube_unit {N r : ℕ} (np : 0<N) (odd : Odd r) (level : r^2∣N) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (fun z ↦ etaRatio (r^2) z^3) ∧
      openDivisor np.ne' f = 0 ∧ ∀ n, rationalFourierPattern 2 N f n = if r^2∣n then 0 else 1 := by
  have rp : 0<r := Nat.pos_of_ne_zero (fun e ↦ (by decide : ¬Odd (0:ℕ)) (e ▸ odd))
  obtain ⟨b,hb⟩ := eight_dvd_one_sub_square odd
  obtain ⟨f,rep,dv,_,pat⟩ := lift_eta_pair np level (by decide : 3∣24) b
    (by push_cast; linear_combination 3*hb) (fun _ hg z ↦ eta_ratio_invariant_of_phase
      (pow_pos rp 2) odd.pow 3 (fun c cp oc a b d det ↦ by
        obtain ⟨k,h⟩ := odd_square_dilation_phase rp cp odd oc a b d det
        exact ⟨k,by rw [h]; ring⟩) hg z)
  exact ⟨f,rep,dv,fun n ↦ by simpa only [show ((3:ℕ):ZMod 2)=1 by decide] using pat 2 n⟩

/-- At every multiple of r² with gcd(r,6)=1, the eta ratio itself is a
rational modular unit with the prescribed pattern, as used in §4 of the paper. -/
theorem odd_square_eta_unit {N r : ℕ} (np : 0<N) (odd : Odd r) (three : ¬3∣r) (level : r^2∣N) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (etaRatio (r^2)) ∧
      openDivisor np.ne' f = 0 ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), rationalFourierPattern ℓ N f n = if r^2∣n then 0 else 1 := by
  have rp : 0<r := Nat.pos_of_ne_zero (fun e ↦ (by decide : ¬Odd (0:ℕ)) (e ▸ odd))
  have nr : (r:ZMod 3) ≠ 0 := fun h ↦ three ((ZMod.natCast_eq_zero_iff r 3).mp h)
  have sq := (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2=1) _ nr
  have d3 : (3:ℤ)∣1-(r:ℤ)^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by push_cast; rw [sq,sub_self])
  have d24 := (by norm_num : IsCoprime (8:ℤ) 3).mul_dvd (eight_dvd_one_sub_square odd) d3
  obtain ⟨b,hb⟩ := d24
  obtain ⟨f,rep,dv,_,pat⟩ := lift_eta_pair np level (by decide : 1∣24) b
    (by push_cast; linear_combination hb) (fun _ hg z ↦ eta_ratio_invariant_of_phase
      (pow_pos rp 2) odd.pow 1 (fun c cp oc a b d det ↦ by
        simpa only [Nat.cast_one,one_mul] using odd_square_dilation_phase_twentyfour rp cp odd oc three a b d det) hg z)
  refine ⟨f,by simpa using rep,dv,?_⟩
  intro ℓ _ n
  simpa only [Nat.cast_one] using pat ℓ n

end OggCES.J0.DyadicCharacter

