import OggCES.EtaEightCharacter
import OggCES.EtaPairCoordinates
import OggCES.TernaryDivisorPatterns

/-! # Rational eta quotients with a prescribed difference of Euler indicators -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor ModularForm UpperHalfPlane CongruenceSubgroup CubicCharacter
open scoped MatrixGroups

private theorem gamma_monotone {N m : ℕ} (lev : m ∣ N) {g : SL(2,ℤ)} (hg : g ∈ Gamma0 N) : g ∈ Gamma0 m := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd] at hg ⊢
  exact (Int.natCast_dvd_natCast.mpr lev).trans hg

theorem pair_invariant {N d t : ℕ} (dp : 0 < d) (tp : 0 < t) (rt : (t : ZMod 3) = 1)
    (lev : d*t ∣ N) {g : SL(2,ℤ)} (hg : g ∈ Gamma0 N) (z : ℍ) :
    (eta ((d:ℂ)*(g • z : ℍ))/eta (((d*t:ℕ):ℂ)*(g • z : ℍ)))^8 =
      (eta ((d:ℂ)*z)/eta (((d*t:ℕ):ℂ)*z))^8 := by
  obtain ⟨h,⟨mem,rel⟩,_⟩ := dilation_existsUnique dp g (gamma_monotone lev hg)
  obtain ⟨j,⟨_,conj⟩,_⟩ := dilation_existsUnique (M := 1) tp h (by simpa using mem.1)
  have e := eta_ratio_dilated_invariant tp rt conj (dilatePoint d dp z)
  rw [← CDT.Ihara.dilation_smul dp rel] at e
  simpa only [dilatePoint,Nat.cast_mul,mul_assoc,mul_left_comm] using e

/-- The actual modular unit at level N represented by (η(dz)/η(dtz))⁸.
Its Euler pattern is eight times the difference of the two divisibility indicators. -/
theorem rational_pair_unit {N d t : ℕ} (pos : 0 < N) (dp : 0 < d) (tp : 0 < t)
    (rt : (t : ZMod 3) = 1) (lev : d*t ∣ N) :
    ∃ f : Functions N, RationalUnit.RepresentsUnit f (fun z : ℍ ↦ (eta ((d:ℂ)*z)/eta (((d*t:ℕ):ℂ)*z))^8) ∧
      openDivisor pos.ne' f = 0 ∧ ∀ n>0, PadicDisc.rationalFourierPattern 3 N f n = pairPattern d (d*t) n := by
  have hd : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans lev,pos.ne'⟩
  have he : d*t ∈ N.divisors := Nat.mem_divisors.mpr ⟨lev,pos.ne'⟩
  have multiple : (3:ℤ) ∣ (d:ℤ)-(d*t:ℕ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [rt]
  obtain ⟨b,hb⟩ := multiple
  have ord : (∑ k ∈ N.divisors, (k:ℤ)*(8*pair d (d*t) k)) = 24*b := by
    rw [weighted_pair hd he (fun k ↦ (k:ℤ)) 8,hb]
    ring
  have rep : etaProduct N (fun k ↦ 8*pair d (d*t) k) =
      fun z : ℍ ↦ (eta ((d:ℂ)*z)/eta (((d*t:ℕ):ℂ)*z))^8 := funext fun z ↦ pair_product hd he 8 z
  obtain ⟨f,hf,openf,pat⟩ := rational_eta_eight pos _ (pair_sum hd he) b ord
    (by rw [rep]; exact fun _ hg z ↦ pair_invariant dp tp rt lev hg z)
  refine ⟨f,rep ▸ hf,openf,fun n hn ↦ ?_⟩
  rw [pat n hn,pair_euler hd he]
  simp [pairPattern,indicator,apply_ite Int.cast]

/-- The subgroup of patterns realized by genuine rational modular units.
The index zero of every normalized Euler pattern is set to zero. -/
def realized {N : ℕ} (pos : 0 < N) : AddSubgroup (ℕ → ZMod 3) :=
  (openDivisor pos.ne').ker.map (PadicDisc.rationalFourierPattern 3 N)

theorem pair_mem {N d t : ℕ} (pos : 0 < N) (dp : 0 < d) (tp : 0 < t) (rt : (t:ZMod 3)=1)
    (lev : d*t ∣ N) : pairPattern d (d*t) ∈ realized pos := by
  obtain ⟨f,_,hz,hp⟩ := rational_pair_unit pos dp tp rt lev
  refine ⟨f,hz,funext fun n ↦ ?_⟩
  cases n with
  | zero => change 0 = pairPattern d (d*t) 0; simp [pairPattern,indicator]
  | succ n => exact hp _ (Nat.succ_pos n)

end OggCES.J0.TernaryUnits
