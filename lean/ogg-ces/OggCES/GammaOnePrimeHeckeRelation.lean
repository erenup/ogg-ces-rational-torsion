import OggCES.GammaOnePrimeCuspidalTorsion
import OggCES.GammaOneCompactHeckeRelation

/-! # The prime-level Hecke relation at primes different from the pattern characteristic -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open ModularCurve AlgebraicCurve OggCES.J1.Cuspidal
variable {p r ℓ : ℕ} [Fact p.Prime] [Fact r.Prime] [Fact ℓ.Prime]
local notation "F" => x1FunctionField p

/-- At every good prime r distinct from ℓ the Hecke quotient on X₁(p) is a
rational scalar times an ℓ-th power for any rational function whose open
divisor is divisible by ℓ. -/
theorem prime_quotient_power (large : 5 ≤ p) (good : r.Coprime p) (diff : r ≠ ℓ)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) :
    ∃ c : ℚˣ, ∃ h : Fˣ, quotient good f = Units.map (algebraMap ℚ F).toMonoidHom c * h^ℓ := by
  apply quotient_power_of_cusp_action good diff (prime_invariant_cuspidal_torsion large) _ f orders
  intro B
  exact theta_prime_invariant_cusp p large good B.val.val B.property.1 B.property.2

/-- The prime step of Lemma H on the open curve, with both geometric cusp
inputs discharged, for all prime levels p≥5 and r distinct from ℓ. -/
theorem prime_hecke_step (large : 5 ≤ p) (good : r.Coprime p) (diff : r ≠ ℓ)
    (f : Fˣ) (orders : OpenDivisible p ℓ f) (n : ℕ) (pos : 0<n) :
    Fourier.pattern p ℓ (.ofMul f) (n*r) =
      Fourier.pattern p ℓ (.ofMul (translate p (ZMod.unitOfCoprime r good) f)) n := by
  obtain ⟨c,h,power⟩ := prime_quotient_power large good diff f orders
  exact prime_step_of_scalar_power good f h c power n pos

/-- At each positive index prime to p and ℓ, the Euler exponent is the first
exponent of the diamond translate by that index. -/
theorem prime_pattern_away (large : 5 ≤ p) (n : ℕ) :
    0<n → ∀ (good : n.Coprime p), n.Coprime ℓ → ∀ f : Fˣ, OpenDivisible p ℓ f →
      Fourier.pattern p ℓ (.ofMul f) n =
        Fourier.pattern p ℓ (.ofMul (translate p (ZMod.unitOfCoprime n good) f)) 1 := by
  induction n using induction_on_primes with
  | zero => intro h; omega
  | one =>
    intro _ good _ f _
    have e : ZMod.unitOfCoprime 1 good = (1 : (ZMod p)ˣ) := Units.ext (by simp [ZMod.coe_unitOfCoprime])
    have one : translate p 1 f = f := Units.ext (congrArg
      (fun a : F ≃ₐ[ℚ] F ↦ a f.val) (Diamond.pullback_one p))
    rw [e,one]
  | prime_mul q k prime ih =>
    intro pos good away f hf
    have cop := Nat.Coprime.of_dvd_left (dvd_mul_right q k) good
    have other := Nat.Coprime.of_dvd_left (dvd_mul_right q k) away
    have diff : q ≠ ℓ := (Nat.coprime_primes prime (Fact.out : ℓ.Prime)).mp other
    have kc := Nat.Coprime.of_dvd_left (dvd_mul_left k q) good
    have ka := Nat.Coprime.of_dvd_left (dvd_mul_left k q) away
    have kp := Nat.pos_of_mul_pos_left pos
    let a := ZMod.unitOfCoprime q cop
    let b := ZMod.unitOfCoprime k kc
    let : Fact q.Prime := ⟨prime⟩
    have mult : b*a = ZMod.unitOfCoprime (q*k) good := by
      apply Units.ext
      simp [a,b,ZMod.coe_unitOfCoprime,mul_comm]
    have comp : translate p b (translate p a f) = translate p (b*a) f :=
      Units.ext (Diamond.pullback_mul p b a f.val).symm
    calc
      _ = Fourier.pattern p ℓ (.ofMul (translate p a f)) k := by
        rw [Nat.mul_comm q k]
        exact prime_hecke_step large cop diff f hf k kp
      _ = Fourier.pattern p ℓ (.ofMul (translate p b (translate p a f))) 1 :=
        ih kp kc ka _ (translated_divisible hf a)
      _ = _ := by rw [comp,mult]

end OggCES.J1.HeckeRelation

