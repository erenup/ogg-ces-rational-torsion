import OggCES.CubicInertLevelReduction
import OggCES.CubicInertInteriorOrder
import OggCES.OpenFactorizationFromPrimary

/-! # Reduction of the inert-prime family to the primary containment at level 3K -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open IntegralFourier FourierDivisor CubicDescent

/-- For K with every prime factor 2 modulo 3, the three-primary cuspidal containment
at 3K implies the cubic factorization at all levels 3ᵛK with v ≥ 2.
The K = 1 case needs no lower-level input. -/
theorem inert_factorization_of_primary_base {K : ℕ} (kp : 0 < K)
    (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2) [NeZero (3*K)]
    (lower : 1 < K → AddCommGroup.primaryComponent (rationalJZero (3*K)) 3 ≤ rationalCuspidalPoints (3*K))
    (k : ℕ) {N : ℕ} (np : 0 < N) (shape : N = 3^(k+2)*K) :
    OggCES.UnitFactorization (openDivisor np.ne') 3 := by
  apply inert_factorization_of_base kp inert _ k np shape
  intro hk f hf
  obtain ⟨s,sp,div⟩ := Nat.exists_prime_and_dvd (by omega : K ≠ 1)
  have mp : 0 < 3*K := by positivity
  have coarse := (open_iff_interior_inert mp (div.trans (dvd_mul_left K 3)) (inert s sp div) f).mpr hf
  obtain ⟨D,hD⟩ := coarse
  exact ((open_factorization_iff_primary (N:=3*K) (by decide : Nat.Prime 3)).mpr (lower hk)) f D hD

/-- Theorem A at three on the higher inert-prime tower from the single rational
Jacobian containment at 3K. -/
theorem inert_primary_of_primary_base {K N : ℕ} (kp : 0 < K)
    (inert : ∀ q : ℕ, q.Prime → q ∣ K → (q:ZMod 3) = 2) [NeZero (3*K)] [NeZero N]
    (lower : 1 < K → AddCommGroup.primaryComponent (rationalJZero (3*K)) 3 ≤ rationalCuspidalPoints (3*K))
    (k : ℕ) (shape : N = 3^(k+2)*K) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J 3
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P :=
  primary_equalities_of_open_factorization (by decide : Nat.Prime 3)
    (inert_factorization_of_primary_base kp inert lower k (NeZero.pos N) shape)

end OggCES.J0.UpstreamModular
