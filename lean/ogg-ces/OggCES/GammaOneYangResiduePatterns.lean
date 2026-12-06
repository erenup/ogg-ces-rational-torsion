import OggCES.GammaOneYangRationalFunctions

/-! # The Euler pattern of the rational Yang function in residue-class coordinates -/

noncomputable section

namespace OggCES.J1.Yang

open OggCES.J1 ModularCurve

/-- The representative between 1 and (N−1)/2 of a nonzero residue modulo sign
at an odd level. Multiples of N have representative zero. -/
def representative (N n : ℕ) : ℕ := min (n%N) (N-n%N)

theorem representative_spec {N n : ℕ} (odd : Odd N) (off : ¬ N ∣ n) :
    representative N n ∈ indices N ∧
      ((n:ZMod N)=(representative N n:ZMod N) ∨ (n:ZMod N)=-(representative N n:ZMod N)) := by
  obtain ⟨k,hk⟩ := odd
  have hn : 0<N := by omega
  have bound := Nat.mod_lt n hn
  have pos : 0 < n%N := Nat.pos_of_ne_zero fun z ↦ off (Nat.dvd_of_mod_eq_zero z)
  unfold representative indices
  by_cases l : n%N ≤ N-n%N
  · rw [min_eq_left l]
    exact ⟨Finset.mem_Icc.mpr ⟨pos,by omega⟩,Or.inl (ZMod.natCast_mod n N).symm⟩
  · rw [min_eq_right (by omega : N-n%N ≤ n%N)]
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Or.inr ?_⟩
    rw [Nat.cast_sub bound.le,ZMod.natCast_self,zero_sub,neg_neg,ZMod.natCast_mod]

private theorem neg_distinct {N i g : ℕ} (hi : i ∈ indices N) (hg : g ∈ indices N) :
    (i:ZMod N) ≠ -(g:ZMod N) := by
  have ib := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((N-1)/2) from hi)
  have gb := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from hg)
  intro eqn
  have zero : ((i+g:ℕ):ZMod N)=0 := by rw [Nat.cast_add,eqn,neg_add_cancel]
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i + g) (by omega : i + g < N))
    ((ZMod.natCast_eq_zero_iff _ _).mp zero)

theorem exponents_residue {N i k : ℕ} (m : ℕ → ℤ) (hi : i ∈ indices N)
    (cls : ((k+1:ℕ):ZMod N)=(i:ZMod N) ∨ ((k+1:ℕ):ZMod N)=-(i:ZMod N)) :
    exponents N m k = m i := by
  classical
  have ib := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((N-1)/2) from hi)
  have pick (g : ℕ) (hg : g ∈ indices N) : residueExponent N g k = if g=i then 1 else 0 := by
    have gb := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from hg)
    have same : (i:ZMod N)=(g:ZMod N) ↔ i=g := by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have symmEq : (i=g) ↔ g=i := eq_comm
    rcases cls with eqn|eqn
    · simp only [residueExponent,eqn,if_neg (neg_distinct hi hg),add_zero,same,symmEq]
    · have ne : -(i:ZMod N) ≠ (g:ZMod N) := (neg_distinct hg hi).symm
      simp only [residueExponent,eqn,if_neg ne,zero_add,neg_inj,same,symmEq]
  simp only [exponents,Finset.sum_apply]
  calc
    _ = ∑ g ∈ indices N, (if g=i then m g else 0) := by
      apply Finset.sum_congr rfl
      intro g hg
      change m g • residueExponent N g k = _
      rw [zsmul_eq_mul,pick g hg]
      split_ifs <;> simp
    _ = _ := by simp [hi]

theorem exponents_multiple {N k : ℕ} (m : ℕ → ℤ) (divides : N ∣ k+1) :
    exponents N m k = 0 := by
  simp only [exponents,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro g hg
  have b := Finset.mem_Icc.mp (show g ∈ Finset.Icc 1 ((N-1)/2) from hg)
  have nz : (g:ZMod N) ≠ 0 := fun z ↦ (Nat.not_dvd_of_pos_of_lt (by omega : 0<g) (by omega : g<N))
    ((ZMod.natCast_eq_zero_iff _ _).mp z)
  change m g • residueExponent N g k = 0
  simp [residueExponent,(ZMod.natCast_eq_zero_iff _ _).mpr divides,nz,nz.symm]

/-- The exact pattern vanishes on multiples of N and otherwise reads the signed
residue representative. The functions here lie in ℚ(X₁(N)). -/
theorem rationalFunction_pattern_at (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (odd : Odd N)
    (m : ℕ → ℤ) (h : YangLattice N m) {n : ℕ} (pos : 0 < n) :
    Fourier.pattern N ℓ (.ofMul (rationalFunction N odd m h)) n =
      if N ∣ n then 0 else (m (representative N n):ZMod ℓ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [rationalFunction_pattern]
  split_ifs with hd
  · rw [exponents_multiple m hd,Int.cast_zero]
  · obtain ⟨hg,cls⟩ := representative_spec odd hd
    rw [exponents_residue m hg cls]

private theorem representative_prime_to {p N n : ℕ} (hp : p ∣ N) (odd : Odd N) (np : ¬ p ∣ n) :
    ¬ p ∣ representative N n := by
  intro h
  obtain ⟨_,cls⟩ := representative_spec odd (fun e ↦ np (hp.trans e))
  let ρ := ZMod.castHom hp (ZMod p)
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  apply np
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rcases cls with eqn|eqn
  · simpa only [map_natCast,zero] using congrArg ρ eqn
  · simpa only [map_natCast,map_neg,zero,neg_zero] using congrArg ρ eqn

/-- At prime-power levels with exponent at least two every prescribed residue
pattern away from p is obtained from an actual rational Yang function. -/
theorem prime_power_realization {p ℓ a : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (different : ℓ ≠ p) (ha : 2 ≤ a) (c : ℕ → ZMod ℓ) :
    ∃ (m : ℕ → ℤ) (h : YangLattice (p^a) m), ∀ n > 0, ¬ p ∣ n →
      Fourier.pattern (p^a) ℓ (.ofMul (rationalFunction (p^a)
        (((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow) m h)) n =
          c (representative (p^a) n) := by
  have prime := (Fact.out : p.Prime)
  have odd : Odd (p^a) := (prime.odd_of_ne_two (by omega)).pow
  obtain ⟨m,h,match_⟩ := primePower_pattern prime large (Fact.out : ℓ.Prime) different ha
    (fun g ↦ ((c g).val:ℤ))
  refine ⟨m,h,fun n pos off ↦ ?_⟩
  have dvd : p ∣ p^a := dvd_pow_self _ (by omega)
  have non : ¬ p^a ∣ n := fun e ↦ off (dvd.trans e)
  have g := representative_spec odd non
  rw [rationalFunction_pattern_at _ _ _ _ _ pos,if_neg non]
  have congruence := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr
    (match_ _ g.1 (representative_prime_to dvd odd off))
  simpa only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero] using congruence

end OggCES.J1.Yang
