module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.ZMod.Units

/-! Signed primes in prescribed progressions for Serre's diagonal commutation
argument over ℚ. A sign suffices in place of a product of two primes. -/
@[expose] public section
namespace OggCES.CDT.Mennicke

/-- In a prescribed invertible residue class modulo m one can find a signed
prime of arbitrarily large absolute value whose absolute value is not 1 mod t. -/
theorem signed_prime_avoiding {m t : ℕ} (hm : 0 < m) (ht : 2 < t)
    (a : ZMod m) (ha : IsUnit a) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ ((q : ZMod m) = a ∨ -(q : ZMod m) = a) ∧ ¬ t ∣ q-1 := by
  have hprod : 0 < m*t := Nat.mul_pos hm (by omega)
  let _ : NeZero (m*t) := ⟨hprod.ne'⟩
  let r := ZMod.castHom (dvd_mul_right m t) (ZMod m)
  let s := ZMod.castHom (dvd_mul_left t m) (ZMod t)
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective (dvd_mul_right m t) ha.unit
  have base : r (u : ZMod (m*t)) = a := (congrArg Units.val hu).trans ha.unit_spec
  have alt : ∃ v : (ZMod (m*t))ˣ, (r (v:ZMod (m*t)) = a ∨ -r (v:ZMod (m*t)) = a) ∧ s (v:ZMod (m*t)) ≠ 1 := by
    by_cases e : s (u:ZMod (m*t)) = 1
    · refine ⟨-u,Or.inr (by simpa using base),?_⟩
      let _ : Fact (2 < t) := ⟨ht⟩
      simpa only [Units.val_neg,map_neg,e] using (ZMod.neg_one_ne_one (n := t))
    · exact ⟨u,Or.inl base,e⟩
  obtain ⟨v,hv,avoid⟩ := alt
  obtain ⟨q,hq,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod v.isUnit bound
  have eqr : (q:ZMod m) = r (v:ZMod (m*t)) := by rw [← res,map_natCast]
  have eqs : (q:ZMod t) = s (v:ZMod (m*t)) := by rw [← res,map_natCast]
  refine ⟨q,hq,prime,eqr ▸ hv,?_⟩
  intro h
  apply avoid
  rw [← eqs]
  have z := (ZMod.natCast_eq_zero_iff (q-1) t).mpr h
  rw [Nat.cast_sub prime.one_le,Nat.cast_one,sub_eq_zero] at z
  exact z

/-- For any prime ℓ, the integer (q−1)/2 can be made prime to ℓ, even if
ℓ divides the prescribed progression modulus. -/
theorem signed_prime_half_order {m ℓ : ℕ} (hm : 0 < m) (hℓ : ℓ.Prime)
    (a : ZMod m) (ha : IsUnit a) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ ((q : ZMod m) = a ∨ -(q : ZMod m) = a) ∧
      2*((q-1)/2) = q-1 ∧ ¬ ℓ ∣ (q-1)/2 := by
  obtain ⟨q,hq,prime,signed,avoid⟩ := signed_prime_avoiding hm (t := 2*ℓ)
    (by have := hℓ.two_le; omega) a ha (max 2 bound)
  have odd := prime.odd_of_ne_two (by omega)
  have even : 2 ∣ q-1 := by obtain ⟨u,hu⟩ := odd; exact ⟨u,by omega⟩
  have exactDiv := Nat.mul_div_cancel' even
  refine ⟨q,by omega,prime,signed,exactDiv,?_⟩
  intro h
  apply avoid
  rw [← exactDiv]
  exact Nat.mul_dvd_mul_left _ h

/-- Alter one entry by a multiple of the chosen modulus while making the new
entry divide p^(2k)−1 for some k prime to the specified prime ℓ. -/
theorem adjust_entry {p : ℕ} (pp : p.Prime) (a n : ℤ) (hn : n ≠ 0) (ha : IsCoprime n a)
    {ℓ : ℕ} (prime : ℓ.Prime) : ∃ (k : ℕ) (v : ℤ), ¬ ℓ ∣ k ∧ a+n*v ∣ (p:ℤ)^(2*k)-1 := by
  let m := n.natAbs
  have mp : 0 < m := Int.natAbs_pos.mpr hn
  have unit : IsUnit (a : ZMod m) := (ZMod.isUnit_intCast_iff_isCoprime _ _).mpr
    (ha.of_isCoprime_of_dvd_left Int.natAbs_dvd_self)
  obtain ⟨q,hq,pq,sign,halfeq,avoid⟩ := signed_prime_half_order mp prime a unit p
  have fermat : (q:ℤ) ∣ (p:ℤ)^(2*((q-1)/2))-1 := by
    rw [halfeq]
    apply Int.prime_dvd_pow_sub_one pq
    exact Nat.isCoprime_iff_coprime.mpr ((pp.coprime_iff_not_dvd).mpr
      (fun h ↦ hq.ne ((Nat.prime_dvd_prime_iff_eq pp pq).mp h)))
  have signed : ∃ z : ℤ, (z:ZMod m) = a ∧ z ∣ (p:ℤ)^(2*((q-1)/2))-1 := by
    rcases sign with h | h
    · exact ⟨q,by simpa using h,fermat⟩
    · exact ⟨-(q:ℤ),by simpa using h,neg_dvd.mpr fermat⟩
  obtain ⟨z,res,dv⟩ := signed
  have eqmod : a ≡ z [ZMOD n.natAbs] := (ZMod.intCast_eq_intCast_iff _ _ _).mp res.symm
  obtain ⟨v,hv⟩ := (Int.modEq_natAbs.mp eqmod).dvd
  exact ⟨(q-1)/2,v,avoid,by convert dv using 1; omega⟩

end OggCES.CDT.Mennicke
