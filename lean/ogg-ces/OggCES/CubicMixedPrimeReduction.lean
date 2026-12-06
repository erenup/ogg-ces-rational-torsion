import OggCES.CubicGoodPartDescent
import OggCES.CubicInertPrimaryReduction

/-! # The cubic mixed-prime induction on the modular Jacobian -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open IntegralFourier FourierDivisor LargePrime TernaryUnits CubicDescent

/-- Fix a nontrivial K supported on primes congruent to two modulo three. The
three-primary cuspidal containment at the shallow levels 3KE, for E supported
on primes congruent to one, suffices at every 3ᵛKD with v positive. -/
theorem mixed_factorization_of_shallow_primary {K : ℕ} (nontriv : 1 < K)
    (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2)
    (lower : ∀ {L : ℕ} [NeZero L], ∀ E : ℕ, 0 < E → GoodFactors E → L = 3*K*E →
      AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L)
    (k : ℕ) {D N : ℕ} (dp : 0 < D) (good : GoodFactors D) (np : 0 < N) (shape : N = 3^(k+1)*K*D) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  have kp : 0 < K := by omega
  let _ : NeZero (3*K) := ⟨(by positivity : 0 < 3*K).ne'⟩
  have single := lower (L:=3*K) 1 (by decide) (fun q hq d ↦ (hq.not_dvd_one d).elim) (Nat.mul_one _).symm
  obtain ⟨s,hs,ds⟩ := Nat.exists_prime_and_dvd (by omega : K ≠ 1)
  induction k generalizing D N with
  | zero =>
    let _ : NeZero N := ⟨np.ne'⟩
    apply (open_factorization_iff_primary (N:=N) (by decide : Nat.Prime 3)).mpr
    exact lower D dp good (by simpa using shape)
  | succ k ih =>
    let B := 3^(k+1)*K
    have bp : 0 < B := by dsimp [B]; positivity
    have three : 3 ∣ B := ⟨3^k*K,by dsimp [B]; ring⟩
    have dsB : s ∣ B := ds.trans (dvd_mul_left K (3^(k+1)))
    refine factorization_good_part_step bp three ?_ ?_ good np
      (shape.trans (by dsimp [B]; ring))
    · exact inert_factorization_of_primary_base kp inert (fun _ ↦ single) k
        (Nat.mul_pos (by decide : 0 < 3) bp) (by dsimp [B]; ring)
    · intro E ep ge r _ _ y inside _
      have lp := Nat.mul_pos bp ep
      have dsL : s ∣ B*E := dvd_mul_of_dvd_left dsB E
      obtain ⟨A,hA⟩ := (open_iff_interior_inert lp dsL (inert s hs ds) y).mpr inside
      exact ih ep ge lp rfl y A hA

/-- The three-primary equalities on actual rational Jacobians at all these levels. -/
theorem mixed_primary_of_shallow_primary {K : ℕ} (nontriv : 1 < K)
    (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2)
    (lower : ∀ {L : ℕ} [NeZero L], ∀ E : ℕ, 0 < E → GoodFactors E → L = 3*K*E →
      AddCommGroup.primaryComponent (rationalJZero L) 3 ≤ rationalCuspidalPoints L)
    (k : ℕ) {D N : ℕ} [NeZero N] (dp : 0 < D) (good : GoodFactors D) (shape : N = 3^(k+1)*K*D) :
    let P := AddCommGroup.primaryComponent (rationalJZero N) 3
    AddCommGroup.torsion (rationalJZero N) ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3)
    (mixed_factorization_of_shallow_primary nontriv inert lower k dp good (NeZero.pos N) shape)

end OggCES.J0.UpstreamModular

