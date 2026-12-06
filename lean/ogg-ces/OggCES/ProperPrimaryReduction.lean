module

public import OggCES.ProperGroupReduction

/-! Prime-primary specialization at all good primes, including the residue characteristic. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction

open CategoryTheory AlgebraicGeometry Scheme MonObj
open scoped MonObj

section powers
variable {S : Scheme} (G : Grp (Over S)) [IsCommMonObj G.X]

theorem powerMap_mul (a b : ℕ) :
    (powerMap G (a*b)).hom.hom.left = (powerMap G a).hom.hom.left ≫ (powerMap G b).hom.hom.left := by
  change _ = ((powerMap G a).hom.hom ≫ (powerMap G b).hom.hom).left
  apply congrArg (fun f : G.X ⟶ G.X ↦ f.left)
  change (𝟙 G.X)^(a*b) = ((𝟙 G.X)^a) ≫ ((𝟙 G.X)^b)
  rw [MonObj.comp_pow,Category.comp_id,pow_mul]

theorem powerMap_primePower_finite (ℓ : ℕ) [IsFinite (powerMap G ℓ).hom.hom.left] (m : ℕ) :
    IsFinite (powerMap G (ℓ^m)).hom.hom.left := by
  induction m with
  | zero =>
    change IsFinite (((𝟙 G.X) ^ (ℓ^0)).left)
    rw [pow_zero,pow_one]
    exact (inferInstance : IsFinite (𝟙 G.X.left))
  | succ m ih =>
    rw [pow_succ,powerMap_mul]
    infer_instance

end powers

variable (p : ℕ) [Fact p.Prime] (G : Grp (Over (Spec ↧ℤ_[p])))
  [IsProper G.X.hom] [IsCommMonObj G.X]

local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra

/-- Actual reduction of generic p-adic points is injective on ℓ-primary torsion
at every p for ℓ an odd prime, assuming only that multiplication by ℓ is finite. -/
theorem properReduction_primary (ℓ : ℕ) (hℓ : ℓ.Prime) (odd : 2 < ℓ)
    [IsFinite (powerMap G ℓ).hom.hom.left] :
    Set.InjOn (properReduction p G) {x | ∃ m : ℕ, x ^ (ℓ^m) = 1} := by
  rintro x ⟨a,ha⟩ y ⟨b,hb⟩ he
  let k := a+b
  have left : x^(ℓ^k) = 1 := by simp [k,pow_add,pow_mul,ha]
  have right : y^(ℓ^k) = 1 := by rw [show k = b+a by dsimp [k]; omega,pow_add,pow_mul,hb,one_pow]
  let _ := powerMap_primePower_finite G ℓ k
  by_cases h : 2 < p
  · exact properReduction_injOn p G h (ℓ^k) (pow_pos hℓ.pos _) left right he
  · have hp := (Fact.out : p.Prime).two_le
    have nd : ¬ p ∣ ℓ^k := by
      intro bad
      have e := (Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp ((Fact.out : p.Prime).dvd_of_dvd_pow bad)
      omega
    exact properReduction_injOn_of_integral p G (ℓ^k)
      (local_injOn_of_affine_power G (ℓ^k) (unit_of_not_dvd p _ nd)) left right he

end OggCES.AffineGroupReduction
