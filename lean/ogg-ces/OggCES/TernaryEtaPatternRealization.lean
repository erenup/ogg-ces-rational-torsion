import OggCES.TernaryEtaPairUnits

/-! # Lemma E3, prescribed Euler exponents of rational modular units -/

noncomputable section
namespace OggCES.J0.TernaryUnits
open IntegralFourier FourierDivisor PadicDisc

private theorem combine {N : ℕ} (pos : 0 < N) (S : Finset ℕ) (a : ℕ → ℤ) (d e : ℕ → ℕ)
    (mem : ∀ k ∈ S, pairPattern (d k) (e k) ∈ realized pos) :
    (fun n ↦ ∑ k ∈ S, (a k:ZMod 3)*pairPattern (d k) (e k) n) ∈ realized pos := by
  have sum := (realized pos).sum_mem fun k hk ↦ (realized pos).zsmul_mem (mem k hk) (a k)
  convert sum using 1
  funext n
  simp [Finset.sum_apply,zsmul_eq_mul]

theorem realize_block {N D s : ℕ} (pos : 0 < N) (hp : 0 < D) (sp : 0 < s) (lev : s*D ∣ N)
    (good : GoodFactors D) (ε : ℕ → ZMod 3) (top : ε D = 0) :
    (fun n ↦ if s ∣ n then ε ((n/s).gcd D) else 0) ∈ realized pos := by
  obtain ⟨a,coord⟩ := block_coefficients hp sp ε top
  rw [← funext coord]
  apply combine pos D.divisors a (s*·) (fun _ ↦ s*D)
  intro k hk
  have dk := Nat.dvd_of_mem_divisors hk
  have kp := Nat.pos_of_mem_divisors hk
  have tp := Nat.div_pos (Nat.le_of_dvd hp dk) kp
  have scale : (s*k)*(D/k) = s*D := by rw [Nat.mul_assoc,Nat.mul_div_cancel' dk]
  simpa only [scale] using pair_mem pos (Nat.mul_pos sp kp) tp
    (residue_one_of_good hp good (Nat.div_dvd_of_dvd dk)) (show (s*k)*(D/k) ∣ N by rwa [scale])

/-- Lemma E3(a) at levels whose prime divisors are all 1 modulo 3. -/
theorem e3_good {D : ℕ} (hp : 0 < D) (good : GoodFactors D) (ε : ℕ → ZMod 3) (top : ε D = 0) :
    ∃ u : Functions D, openDivisor hp.ne' u = 0 ∧ ∀ n, rationalFourierPattern 3 D u n = ε (n.gcd D) := by
  have mem : (fun n : ℕ ↦ ε (n.gcd D)) ∈ realized hp := by
    simpa using realize_block hp hp one_pos (by simp : 1*D ∣ D) good ε top
  obtain ⟨u,hu,hp'⟩ := mem
  exact ⟨u,hu,congrFun hp'⟩

private theorem gcd_three_prod {D n : ℕ} (good : GoodFactors D) (E : ℕ → ZMod 3) :
    E (n.gcd D) + (if 3 ∣ n then E (3*((n/3).gcd D))-E ((n/3).gcd D) else 0) =
      E (n.gcd (3*D)) := by
  by_cases hn : 3 ∣ n
  · obtain ⟨k,rfl⟩ := hn
    have cop := good_coprime_three good
    have eqn : (3*k).gcd D = k.gcd D := by
      simpa [Nat.gcd_comm,Nat.mul_comm] using cop.gcd_mul_right_cancel_right k
    rw [if_pos (dvd_mul_right 3 k),Nat.mul_div_cancel_left _ (by decide : 0<3),Nat.gcd_mul_left,eqn]
    abel
  · have cop := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn)
    have eqn : n.gcd (3*D) = n.gcd D := by
      simpa [Nat.mul_comm] using cop.gcd_mul_right_cancel_right D
    rw [if_neg hn,add_zero,eqn]

/-- Lemma E3(a) with one factor of three. Both vanishing conditions are
used, one for each dilation of the eta products. -/
theorem e3_three_good {D : ℕ} (hp : 0 < D) (good : GoodFactors D) (ε : ℕ → ZMod 3)
    (top : ε (3*D) = 0) (middle : ε D = 0) :
    ∃ u : Functions (3*D), openDivisor (Nat.mul_pos (by decide : 0<3) hp).ne' u = 0 ∧
      ∀ n, rationalFourierPattern 3 (3*D) u n = ε (n.gcd (3*D)) := by
  let pos := Nat.mul_pos (by decide : 0<3) hp
  have first : (fun n : ℕ ↦ ε (n.gcd D)) ∈ realized pos := by
    simpa using realize_block pos hp one_pos (by simp : 1*D ∣ 3*D) good ε middle
  have second := realize_block pos hp (by decide : 0<3) (dvd_refl (3*D)) good
    (fun d ↦ ε (3*d)-ε d) (by simp [top,middle])
  have mem := (realized pos).add_mem first second
  have eqn : (fun n : ℕ ↦ ε (n.gcd D)) +
      (fun n : ℕ ↦ if 3 ∣ n then ε (3*((n/3).gcd D))-ε ((n/3).gcd D) else 0) =
      (fun n : ℕ ↦ ε (n.gcd (3*D))) := funext fun _ ↦ gcd_three_prod good ε
  rw [eqn] at mem
  obtain ⟨u,hu,pat⟩ := mem
  exact ⟨u,hu,congrFun pat⟩

/-- The prime-to-r component of the prescribed divisor pattern at level N. -/
theorem away_mem {N D r : ℕ} (pos : 0 < N) (dp : 0 < D) (rp : 0 < r) (cop : r.Coprime D)
    (rt : (r:ZMod 3)=1) (lev : D*r ∣ N) (ε : ℕ → ZMod 3) :
    (fun n ↦ if r ∣ n then 0 else ε (n.gcd D)) ∈ realized pos := by
  obtain ⟨a,coord⟩ := away_coefficients dp cop ε
  rw [← funext coord]
  apply combine pos D.divisors a (fun k ↦ k) (·*r)
  intro k hk
  exact pair_mem pos (Nat.pos_of_mem_divisors hk) rp rt ((mul_dvd_mul_right (Nat.dvd_of_mem_divisors hk) r).trans lev)

/-- Lemma E3(b) at arbitrary positive level, with D equal to the largest
divisor of N prime to r. -/
theorem e3_away {N r : ℕ} (pos : 0 < N) (prime : r.Prime) (dr : r ∣ N) (rt : (r:ZMod 3)=1)
    (ε : ℕ → ZMod 3) :
    ∃ u : Functions N, openDivisor pos.ne' u = 0 ∧ ∀ n, rationalFourierPattern 3 N u n =
      if r ∣ n then 0 else ε (n.gcd (ordCompl[r] N)) := by
  have cop := Nat.coprime_ordCompl prime pos.ne'
  obtain ⟨u,hu,pat⟩ := away_mem pos (Nat.ordCompl_pos r pos.ne') prime.pos cop rt
    (cop.symm.mul_dvd_of_dvd_of_dvd (Nat.ordCompl_dvd N r) dr) ε
  exact ⟨u,hu,congrFun pat⟩

end OggCES.J0.TernaryUnits
