import OggCES.MarkedTowerGeneration

/-! A matrix acting trivially at full principal level 2N is scalar with one
global sign modulo N, uniformly even at the prime two. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Matrix CongruenceSubgroup
open scoped MatrixGroups

private theorem sign_mod_prime_power {N p k : ℕ} (hp : p.Prime) (dv : p^k ∣ N)
    (a : ℤ) (sq : (a : ZMod (2*N))^2 = 1) :
    (a : ZMod (p^k)) = 1 ∨ (a : ZMod (p^k)) = -1 := by
  have div : ((2*N:ℕ):ℤ) ∣ a^2-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    push_cast
    rw [sq,sub_self])
  have even : (2:ℤ) ∣ a^2-1 := dvd_trans (by push_cast; exact dvd_mul_right _ _) div
  have odd : Odd a := (Int.odd_pow' (by decide : 2≠0)).mp (even_sub_one.mp (even_iff_two_dvd.mpr even))
  obtain ⟨b,rfl⟩ := odd
  have ds : (N:ℤ) ∣ 2*b*(b+1) := by
    obtain ⟨z,hz⟩ := div
    refine ⟨z,?_⟩
    push_cast at hz
    linarith only [hz,show (2*b+1)^2-1 = 2*(2*b*(b+1)) by ring]
  have d : (p:ℤ)^k ∣ 2*b*(b+1) := dvd_trans (by exact_mod_cast dv) ds
  have prime := Nat.prime_iff_prime_int.mp hp
  have pol : (p:ℤ)^k ∣ 2*b ∨ (p:ℤ)^k ∣ 2*(b+1) := by
    by_cases hb : (p:ℤ) ∣ b
    · have nd : ¬(p:ℤ) ∣ b+1 := by
        intro hb'
        exact prime.not_dvd_one (by simpa using dvd_sub hb' hb)
      exact Or.inl (prime.pow_dvd_of_dvd_mul_right k nd d)
    · exact Or.inr (prime.pow_dvd_of_dvd_mul_left k hb (by rwa [show b*(2*(b+1))=2*b*(b+1) by ring]))
  rcases pol with pl|mi
  · left
    apply sub_eq_zero.mp
    rw [← Int.cast_one (R:=ZMod (p^k)), ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using pl
  · right
    apply eq_neg_of_add_eq_zero_left
    rw [← Int.cast_one (R:=ZMod (p^k)), ← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd]
    convert mi using 2 <;> push_cast <;> ring

private theorem trivial_action_core {m : ℕ+} {g : SL(2,ℤ)}
    (fix : ∀ x ∈ principalFixed m, modularGroupAction g x = x) : g ∈ (Gamma0 m).normalCore := by
  let j := (dilatedJGenerator m m.property).value
  have mem : j ∈ principalFixed m := fun h hh ↦
    (dilatedJ_fixed_iff m.property h).mpr (CongruenceSubgroup.Gamma0_mem.mpr (CongruenceSubgroup.Gamma_mem.mp hh).2.2.1)
  intro t
  have eqn := fix _ (modularSlash_mem_principalFixed t (x:=j) mem)
  have e : modularGroupAction (t*g*t⁻¹) j = j := by
    rw [map_mul,map_mul]
    change modularGroupAction t (modularGroupAction g (modularGroupAction t⁻¹ j)) = j
    rw [show modularGroupAction g (modularGroupAction t⁻¹ j) = modularGroupAction t⁻¹ j from by simpa [modularGroupAction] using eqn]
    change (modularGroupAction t * modularGroupAction t⁻¹) j = j
    rw [← map_mul,mul_inv_cancel,map_one]; rfl
  exact (Gamma0 m).inv_mem_iff.mp ((dilatedJ_fixed_iff m.property _).mp e)

theorem sign_of_trivial_principal_action {N : ℕ} (hn : 0<N) {g : SL(2,ℤ)}
    (fix : ∀ x ∈ principalFixed ⟨2*N,by positivity⟩, modularGroupAction g x = x) :
    reduceSL N g = 1 ∨ reduceSL N g = -1 := by
  let m : ℕ+ := ⟨2*N,by positivity⟩
  have core : g ∈ (Gamma0 m).normalCore := trivial_action_core fix
  have dvN : N ∣ (m:ℕ) := dvd_mul_left _ _
  have small := gammaZeroCore_antitone dvN core
  obtain ⟨b,_,diag⟩ := gammaZeroCore_entries core
  have sq := congrArg (Int.cast (R := ZMod m)) ((Matrix.det_fin_two g.val).symm.trans g.property)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_one] at sq
  rw [b, zero_mul,sub_zero,← diag,← pow_two] at sq
  have loc (p k : ℕ) (hp : p.Prime) (dv : p^k ∣ N) :
      ∃ s : ℤˣ, (g 0 0 : ZMod (p^k)) = (s:ℤ) ∧ (reduceSL (p^k) g).val = (s:ℤ) • 1 := by
    have core' := gammaZeroCore_antitone dv small
    rcases sign_mod_prime_power hp dv (g 0 0) sq with left|right
    · exact ⟨1,by simpa using left,scalar_matrix core' 1 (by simpa using left)⟩
    · exact ⟨-1,by simpa using right,scalar_matrix core' (-1) (by simpa using right)⟩
  have marked : ∀ x ∈ markedValues m, modularSlash g x = x := by
    intro x hx
    have hm : x ∈ principalFixed m := by
      rw [principal_generation]
      exact Subfield.subset_closure (Or.inr hx)
    have f := fix x hm
    change modularSlash g⁻¹ x = x at f
    calc
      modularSlash g x = modularSlash g (modularSlash g⁻¹ x) := congrArg _ f.symm
      _ = x := by rw [← modularSlash_mul,inv_mul_cancel,modularSlash_one] 
  have agree : ∃ s : ℤˣ, ∀ p k, ∀ hp : Nat.Prime p, ∀ dv : p^k ∣ N,
      (g 0 0 : ZMod (p^k)) = (s:ℤ) := by
    by_cases large : ∃ p k : ℕ, p.Prime ∧ p^k ∣ N ∧ 2<p^k
    · obtain ⟨p,k,hp,dp,bp⟩ := large
      obtain ⟨s,_,sm⟩ := loc p k hp dp
      refine ⟨s,fun q r hq dq ↦ ?_⟩
      obtain ⟨t,te,tm⟩ := loc q r hq dq
      by_cases big : 2 < q^r
      · have h := signs_agree (M:=primeLevel hq r) (D:=primeLevel hp k) marked
          (dq.trans dvN) (dp.trans dvN) big bp tm sm
        exact h ▸ te
      · exact te.trans (small_signs (by omega) (pow_pos hq.pos _) t s)
    · refine ⟨1, fun p k hp dp ↦ ?_⟩
      obtain ⟨t,te,_⟩ := loc p k hp dp
      exact te.trans (small_signs (by by_contra! e; exact large ⟨p,k,hp,dp,e⟩) (pow_pos hp.pos _) t 1)
  obtain ⟨s,hs⟩ := agree
  have h : (g 0 0 : ZMod N) = (s:ℤ) := by
    apply sub_eq_zero.mp
    rw [← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp dv
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 0-(s:ℤ)) (p^k)).mp (by push_cast; rw [hs p k hp dv,sub_self])
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr e
  have mat := scalar_matrix small s h
  rcases Int.units_eq_one_or s with e|e <;> subst s
  · exact Or.inl (Subtype.ext (by simpa using mat))
  · exact Or.inr (Subtype.ext (by simpa using mat))

end OggCES.J0.CongruenceFourier
