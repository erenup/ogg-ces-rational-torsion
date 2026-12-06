import OggCES.GammaOneGeometricOrderDescent
import OggCES.GammaOneOpenUnitPullback
import OggCES.GammaOneAffineFactorization

/-! # The prime-power induction on the actual open divisor of X₁ -/

noncomputable section

namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve OggCES.J1.Dilation
local notation "C" => AlgebraicClosure ℚ

/-- The coefficients used in the prime-power step are those with index prime to p. -/
def UnitMatchingAway (N p ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] : Prop :=
  ∀ f : (x1FunctionField N)ˣ, (∀ w : GeometricPlace N, 0 ≤ w.ord (geometricJ N) →
    (ℓ:ℤ) ∣ w.ord (rationalFunctionHom (x1FunctionField N) f.val)) →
    ∃ u : (x1FunctionField N)ˣ,
      (∀ w : GeometricPlace N, 0 ≤ w.ord (geometricJ N) → w.ord (rationalFunctionHom (x1FunctionField N) u.val)=0) ∧
      ∀ i > 0, ¬ p ∣ i → Fourier.pattern N ℓ (.ofMul f) i = Fourier.pattern N ℓ (.ofMul u) i

/-- A unit matching away from p and the lower-level factorization give the full
factorization at pM. Both the pullback of the lower unit and the descended
open divisor are checked at all geometric points. -/
theorem affine_factorization_step {p M ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] [NeZero M] [NeZero (p*M)]
    (level : p ∣ M) (large : 3 ≤ M) {k : ℕ} (pk : p*M=p^(k+1)) (cop : p.Coprime ℓ)
    (lower : AffineUnitFactorization M ℓ) (matching : UnitMatchingAway (p*M) p ℓ) :
    AffineUnitFactorization (p*M) ℓ := by
  intro f hf orders
  let F : (x1FunctionField (p*M))ˣ := Units.mk0 f hf
  obtain ⟨u,unit,match_away⟩ := matching F orders
  let Q := F/u
  let U := rationalFunctionHom (x1FunctionField (p*M))
  have Qval : Q.val = f/u.val := (Units.val_div_eq_div_val F u).trans (by rw [show F.val = f from Units.val_mk0 hf])
  have divQ (w : GeometricPlace (p*M)) (hw : 0 ≤ w.ord (geometricJ (p*M))) :
      (ℓ:ℤ) ∣ w.ord (U Q.val) := by
    rw [Qval]
    rw [map_div₀,div_eq_mul_inv,w.ord_mul ((map_ne_zero _).mpr hf) (inv_ne_zero ((map_ne_zero _).mpr u.ne_zero)),
      w.ord_inv,unit w hw,neg_zero,add_zero]
    exact orders w hw
  have supported (i : ℕ) (ip : 0 < i) (off : ¬ p ∣ i) : Fourier.pattern (p*M) ℓ (.ofMul Q) i = 0 := by
    change Fourier.pattern (p*M) ℓ (Additive.ofMul F - Additive.ofMul u) i = 0
    rw [map_sub,Pi.sub_apply,match_away i ip off,sub_self]
  obtain ⟨g,hg,go,c,hc,h,hh,fac⟩ := prime_power_geometric_descent level large pk cop Q divQ supported
  obtain ⟨v,b,hv,hb,gb,ounit⟩ := lower g hg go
  let D := dilationPull (M := M) (Fact.out : p.Prime).pos
  let a : x1FunctionField (p*M) := c
  have ha : a ≠ 0 := by change (c : x1FunctionField (p*M)) ≠ 0; exact_mod_cast hc
  refine ⟨u.val*a*D v,D b*h,mul_ne_zero (mul_ne_zero u.ne_zero ha) ((map_ne_zero _).mpr hv),
    mul_ne_zero ((map_ne_zero _).mpr hb) hh,?_,?_⟩
  · have high : f = u.val * Q.val := by
      rw [Qval,mul_div_cancel₀ f u.ne_zero]
    calc
      f = u.val * Q.val := high
      _ = _ := by rw [fac,gb,map_mul,map_pow,mul_pow]; dsimp only [a,D]; ring
  · intro w hw
    have co : w.ord (U a)=0 := by
      change w.ord (U (c : x1FunctionField (p*M)))=0
      rw [map_ratCast,← map_ratCast (algebraMap C ↥(x1FunctionFieldBar (p*M))) c]
      exact ConstantReduction.ord_algebraMap w (by exact_mod_cast hc)
    change w.ord (U (u.val*a*D v))=0
    rw [map_mul,map_mul,w.ord_mul (mul_ne_zero ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr ha))
      ((map_ne_zero U).mpr ((map_ne_zero D).mpr hv)), w.ord_mul ((map_ne_zero _).mpr u.ne_zero) ((map_ne_zero _).mpr ha),
      unit w hw,co,dilationPull_open_unit v ounit w hw,add_zero,add_zero]

/-- The induction in the prime-power theorem needs the prime-level case and
matching of the coefficients prime to p at the successive higher levels. -/
theorem prime_power_affine_factorization (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (distinct : ℓ ≠ p) (base : AffineUnitFactorization p ℓ)
    (matching : ∀ k : ℕ, UnitMatchingAway (p*p^(k+1)) p ℓ) (k : ℕ) :
    AffineUnitFactorization (p^(k+1)) ℓ := by
  induction k with
  | zero => simpa only [Nat.zero_add,pow_one] using base
  | succ k ih =>
    rw [pow_succ' p (k+1)]
    have dvd : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero _)
    have big : 3 ≤ p^(k+1) := (by omega : 3 ≤ p).trans (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) dvd)
    exact affine_factorization_step dvd big (pow_succ' p (k+1)).symm
      ((Nat.coprime_primes Fact.out Fact.out).mpr distinct.symm) ih (matching k)

end OggCES.J1.Cuspidal

