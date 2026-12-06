import OggCES.GammaOneDiamondOrders
import OggCES.GammaOneYangModularUnits
import Mathlib.Data.Nat.Factorization.Induction

/-! # Prime-step Hecke relations and signed residue classes of Euler exponents on X₁(N) -/

noncomputable section
namespace OggCES.J1.HeckeRelation

open OggCES.J1 ModularCurve Cuspidal

variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime]

/-- The geometric open-divisor condition in HN. -/
def OpenDivisible (N ℓ : ℕ) [NeZero N] (f : (x1FunctionField N)ˣ) : Prop :=
  ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
    (ℓ : ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val)

def translate (N : ℕ) (d : (ZMod N)ˣ) : (x1FunctionField N)ˣ →* (x1FunctionField N)ˣ :=
  Units.map (Diamond.pullback N d).toMonoidHom

omit [Fact ℓ.Prime] in
theorem translated_divisible {f : (x1FunctionField N)ˣ} (hf : OpenDivisible N ℓ f) (d : (ZMod N)ˣ) :
    OpenDivisible N ℓ (translate N d f) :=
  Diamond.pullback_open_orders N d ℓ f.val hf

private theorem translate_mul (a b : (ZMod N)ˣ) (f : (x1FunctionField N)ˣ) :
    translate N a (translate N b f) = translate N (a*b) f :=
  Units.ext (Diamond.pullback_mul N a b f.val).symm

/-- At every index n coprime to N, the prime-step law identifies its exponent
with the first exponent of the actual diamond translate by n. -/
theorem index_of_prime_steps
    (step : ∀ (r : ℕ) (_ : r.Prime) (good : r.Coprime N)
      (f : (x1FunctionField N)ˣ), OpenDivisible N ℓ f → ∀ k > 0,
      Fourier.pattern N ℓ (.ofMul f) (k*r) =
        Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) k)
    (n : ℕ) : 0 < n → ∀ (cop : n.Coprime N) (f : (x1FunctionField N)ˣ), OpenDivisible N ℓ f →
      Fourier.pattern N ℓ (.ofMul f) n =
        Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime n cop) f)) 1 := by
  induction n using induction_on_primes with
  | zero => intro hn; omega
  | one =>
    intro _ cop f _
    have u : ZMod.unitOfCoprime 1 cop = (1 : (ZMod N)ˣ) :=
      Units.ext (by simp [ZMod.coe_unitOfCoprime])
    rw [u]
    have fixed : translate N 1 f = f := Units.ext (congrArg
      (fun a : x1FunctionField N ≃ₐ[ℚ] x1FunctionField N ↦ a f.val) (Diamond.pullback_one N))
    rw [fixed]
  | prime_mul r k pr ih =>
    intro positive cop f hf
    have good := Nat.Coprime.of_dvd_left (dvd_mul_right r k) cop
    have kc := Nat.Coprime.of_dvd_left (dvd_mul_left k r) cop
    have hk : 0 < k := Nat.pos_of_mul_pos_left positive
    let a := ZMod.unitOfCoprime r good
    let b := ZMod.unitOfCoprime k kc
    have mult : b*a = ZMod.unitOfCoprime (r*k) cop := by
      apply Units.ext
      simp [a,b,ZMod.coe_unitOfCoprime,mul_comm]
    calc
      _ = Fourier.pattern N ℓ (.ofMul (translate N a f)) k := by
        rw [Nat.mul_comm r k]
        exact step r pr good f hf k hk
      _ = Fourier.pattern N ℓ (.ofMul (translate N b (translate N a f))) 1 :=
        ih hk kc _ (translated_divisible hf a)
      _ = _ := by rw [translate_mul,mult]

/-- The residue function required by the Yang realization is defined by the
first Fourier exponent and takes the same value on a residue and its negative. -/
theorem signed_residue_pattern (odd : Odd N) (level : 1 < N)
    (step : ∀ (r : ℕ) (_ : r.Prime) (good : r.Coprime N) (f : (x1FunctionField N)ˣ),
      OpenDivisible N ℓ f → ∀ k > 0, Fourier.pattern N ℓ (.ofMul f) (k*r) =
        Fourier.pattern N ℓ (.ofMul (translate N (ZMod.unitOfCoprime r good) f)) k)
    (f : (x1FunctionField N)ˣ) (hf : OpenDivisible N ℓ f) :
    ∃ c : ℕ → ZMod ℓ, ∀ n > 0, n.Coprime N →
      Fourier.pattern N ℓ (.ofMul f) n = c (Yang.representative N n) := by
  let coeff (d : (ZMod N)ˣ) := Fourier.pattern N ℓ (.ofMul (translate N d f)) 1
  refine ⟨fun i ↦ if h : i.Coprime N then coeff (ZMod.unitOfCoprime i h) else 0,?_⟩
  intro n hn cop
  have off : ¬ N ∣ n := fun h ↦ (not_lt_of_ge (Nat.le_of_dvd Nat.one_pos
    (cop.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_refl N)))) level
  obtain ⟨_,cls⟩ := Yang.representative_spec odd off
  let k := Yang.representative N n
  have unit : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).mpr cop
  have uk : IsUnit (k : ZMod N) := by
    rcases cls with e|e
    · exact e ▸ unit
    · have negUnit : IsUnit (-(k:ZMod N)) := e ▸ unit
      simpa only [neg_neg] using negUnit.neg
  have ck : k.Coprime N := (ZMod.isUnit_iff_coprime k N).mp uk
  change Fourier.pattern N ℓ (.ofMul f) n = if h : k.Coprime N then coeff (ZMod.unitOfCoprime k h) else 0
  rw [dif_pos ck,index_of_prime_steps step n hn cop f hf]
  change coeff (ZMod.unitOfCoprime n cop) = coeff (ZMod.unitOfCoprime k ck)
  rcases cls with e|e
  · congr 1
    exact Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using e)
  · have negEq : ZMod.unitOfCoprime n cop = -ZMod.unitOfCoprime k ck :=
      Units.ext (by simpa only [ZMod.coe_unitOfCoprime,Units.val_neg] using e)
    rw [negEq]
    simp only [coeff,translate,Diamond.pullback_neg]

/-- In the prime-power induction the actual prime-step relation suffices to
match all exponents away from p by an actual rational modular unit. -/
theorem unit_matching_of_prime_steps {p a : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (different : ℓ ≠ p) (ha : 2 ≤ a)
    (step : ∀ (r : ℕ) (_ : r.Prime) (good : r.Coprime (p^a)) (f : (x1FunctionField (p^a))ˣ),
      OpenDivisible (p^a) ℓ f → ∀ k > 0, Fourier.pattern (p^a) ℓ (.ofMul f) (k*r) =
        Fourier.pattern (p^a) ℓ (.ofMul (translate (p^a) (ZMod.unitOfCoprime r good) f)) k) :
    UnitMatchingAway (p^a) p ℓ := by
  apply Yang.matching_of_residue_patterns large different ha
  intro f hf
  have prime := (Fact.out : p.Prime)
  have odd := (prime.odd_of_ne_two (by omega)).pow (n := a)
  obtain ⟨c,hc⟩ := signed_residue_pattern odd (one_lt_pow₀ prime.one_lt (by omega)) step f hf
  refine ⟨c,fun n hn off ↦ hc n hn ?_⟩
  exact (prime.coprime_iff_not_dvd.mpr off).symm.pow_right a

end OggCES.J1.HeckeRelation

