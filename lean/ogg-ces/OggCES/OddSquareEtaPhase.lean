import OggCES.DyadicDedekindDilation

/-! # The full eta phase for a square prime to six -/

namespace OggCES.J0.DyadicCharacter

/-- For odd r prime to three the unpowered eta ratio has trivial phase.
The mod-eight Jacobi congruence and the mod-three Rademacher congruence
hold for the same integer phase. -/
theorem odd_square_dilation_phase_twentyfour {r c : ℕ} (rp : 0<r) (cp : 0<c)
    (odd : Odd r) (oc : Odd c) (nt : ¬3∣r) (a b d : ℤ) (det : a*d-b*((r^2*c:ℕ):ℤ)=1) :
    ∃ k : ℤ, dilationPhase (r^2) c a d = 24*k := by
  obtain ⟨u,hu⟩ := odd_square_dilation_phase rp cp odd oc a b d det
  obtain ⟨w,hw⟩ := dilation_phase_integral (pow_pos rp 2) cp a b d det
  have nr : (r:ZMod 3) ≠ 0 := fun h ↦ nt ((ZMod.natCast_eq_zero_iff r 3).mp h)
  have sq := (by decide : ∀ x : ZMod 3, x ≠ 0 → x^2=1) _ nr
  have dvd : 3 ∣ r^2-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ rp),Nat.cast_pow,Nat.cast_one,sq,sub_self])
  obtain ⟨v,hv⟩ := Nat.dvd_gcd dvd (by decide : 3 ∣ 12)
  rw [hv] at hw
  have ar : (8:ℤ)*u = (3*(v:ℤ))*w := by exact_mod_cast hu.symm.trans hw
  have d3 : (3:ℤ) ∣ u := (by norm_num : IsCoprime (3:ℤ) 8).dvd_of_dvd_mul_left
    ⟨v*w,by rw [ar]; ring⟩
  obtain ⟨k,hk⟩ := d3
  refine ⟨k,?_⟩
  rw [hu,hk]
  push_cast
  ring

end OggCES.J0.DyadicCharacter

