import OggCES.GammaOneSmallSupportedRoot
import OggCES.GammaOneTowerRootAtInfinity
import OggCES.GammaOneAuxiliaryFourier
import OggCES.GammaOneCubicYangUnit

/-! # Prime-level supported rational functions at all primes distinct from the level -/

noncomputable section
namespace OggCES.J1.PrincipalCharacter

open AlgebraicCurve ModularCurve CongruenceSubgroup OggCES.J0 CongruenceFourier
open OggCES.J1.Cuspidal OggCES.J1.Yang

private theorem adjust_by_cusp_order {N p ℓ k : ℕ} [NeZero N] [Fact p.Prime] [Fact ℓ.Prime]
    (hk : 0<k) (level : N=p^k) (cop : p.Coprime ℓ) (f u : (x1FunctionField N)ˣ)
    (rootF : ∃ y : tower, y^ℓ = (Fourier.towerEmbedding N f.val).val)
    (rootU : ∃ y : tower, y^ℓ = (Fourier.towerEmbedding N u.val).val)
    (orderU : ¬ (ℓ:ℤ) ∣ (infinityPlace N).ord (rationalFunctionHom (x1FunctionField N) u.val)) :
    ∃ i < ℓ, ∃ c : ℚ, c ≠ 0 ∧ ∃ h : (x1FunctionField N)ˣ,
      f.val = (c : x1FunctionField N)*u.val^i*h.val^ℓ := by
  subst N
  let N := p^k
  let E := (slashFixed (Gamma1 N)).subtype.comp (Fourier.towerEmbedding N)
  let I := rationalFunctionHom (x1FunctionField N)
  let w := infinityPlace N
  let d := w.ord (I f.val)
  let e := w.ord (I u.val)
  let t := (d:ZMod ℓ)/(e:ZMod ℓ)
  let i := t.val
  let Q := f/(u^i)
  have ep : (e:ZMod ℓ) ≠ 0 := fun eqn ↦ orderU ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eqn)
  have residue : (ℓ:ℤ) ∣ d-(i:ℤ)*e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [show (i:ZMod ℓ) = (d:ZMod ℓ)/(e:ZMod ℓ) from ZMod.natCast_zmod_val t, div_mul_cancel₀ _ ep, sub_self]
  obtain ⟨y,hy⟩ := rootF
  obtain ⟨v,hv⟩ := rootU
  let Y := y/v^i
  have eqn : E Q.val = Y^ℓ := by
    change E (f/(u^i)).val = (y/v^i)^ℓ
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀, map_pow, div_pow,
      pow_right_comm v i ℓ, hy, hv]
    rfl
  have pos := (Fact.out : ℓ.Prime).pos
  have nz : Y ≠ 0 := fun h ↦ (map_ne_zero E).mpr Q.ne_zero (eqn.trans (by rw [h,zero_pow pos.ne']))
  have du : w.ord (I (u.val^i)) = (i:ℤ)*e := by
    rw [map_pow]
    simpa only [zpow_natCast] using w.ord_zpow (I u.val) (i:ℤ)
  have dq : (ℓ:ℤ) ∣ w.ord (I Q.val) := by
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_div₀, div_eq_mul_inv,
      w.ord_mul ((map_ne_zero I).mpr f.ne_zero) (inv_ne_zero ((map_ne_zero I).mpr (pow_ne_zero _ u.ne_zero))),
      w.ord_inv, du, ← sub_eq_add_neg]
    exact residue
  obtain ⟨h,c,hc,fac⟩ := Fourier.rational_factor_of_tower_root_cusp_order hk pos cop Q (Units.mk0 Y nz) eqn dq
  refine ⟨i, t.val_lt, c, hc, h, ?_⟩
  have cancel : Q.val*u.val^i = f.val := congrArg Units.val (div_mul_cancel f (u^i))
  rw [← cancel, fac]
  ring

private theorem unit_radical {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (odd : Odd p)
    (m : ℕ → ℤ) (hm : YangLattice p m) (mult : ∀ i, (ℓ:ℤ) ∣ m i) :
    ∃ y : tower, y^ℓ = (Fourier.towerEmbedding p (rationalFunction p odd m hm).val).val := by
  let u := rationalFunction p odd m hm
  have orders (v : GeometricPlace p) (hv : 0 ≤ v.ord (geometricJ p)) :
      (ℓ:ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField p) u.val) := by
    rw [rationalFunction_open_unit p odd m hm v hv]
    exact dvd_zero _
  apply (congruence_radicals_of_pattern p ℓ 1 one_pos u orders).1
  funext i
  cases i with
  | zero => rfl
  | succ n =>
    change Fourier.pattern p ℓ (.ofMul (rationalFunction p odd m hm)) (n+1) = 0
    rw [rationalFunction_pattern_at _ _ odd m hm (Nat.succ_pos n)]
    split_ifs with dvd
    · rfl
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mult _)

private theorem supported_yang_factor {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (small : ℓ = 2 ∨ ℓ = 3) (odd : Odd p)
    (f : (x1FunctionField p)ˣ) (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ n>0, ¬p∣n → Fourier.pattern p ℓ (.ofMul f) n=0)
    (m : ℕ → ℤ) (hm : YangLattice p m) (exps : ∀ i, (ℓ:ℤ) ∣ m i)
    (order : ¬(ℓ:ℤ) ∣ (infinityPlace p).ord
      (rationalFunctionHom (x1FunctionField p) (rationalFunction p odd m hm).val)) :
    ∃ i < ℓ, ∃ c : ℚ, c ≠ 0 ∧ ∃ h : (x1FunctionField p)ˣ,
      f.val = (c : x1FunctionField p)*(rationalFunction p odd m hm).val^i*h.val^ℓ := by
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).mpr (by
    rcases small with rfl | rfl <;> omega)
  exact adjust_by_cusp_order (k:=1) (by decide) (pow_one p).symm cop f _
    (prime_supported_small_tower_radical large small f ord off) (unit_radical odd m hm exps) order

/-- The square case of Dj1 with the prescribed unit E₁¹⁶E₂⁻⁴. -/
theorem prime_supported_star_factor {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    (f : (x1FunctionField p)ˣ) (ord : HeckeRelation.OpenDivisible p 2 f)
    (off : ∀ n>0, ¬p∣n → Fourier.pattern p 2 (.ofMul f) n=0) :
    let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    let u := rationalFunction p odd starExponent (star_lattice large)
    ∃ i < 2, ∃ c : ℚ, c ≠ 0 ∧ ∃ h : (x1FunctionField p)ˣ,
      f.val = (c : x1FunctionField p)*u.val^i*h.val^2 := by
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  apply supported_yang_factor large (Or.inl rfl) odd f ord off
  · intro i
    by_cases a : i=1 <;> by_cases b : i=2 <;> simp [starExponent,a,b]
  · rw [star_infinity_order large odd]
    obtain ⟨k,hk⟩ := odd
    omega

/-- The cubic case of Dj1 with the unit v₃³ for every admissible choice
of the exponents x and y from the manuscript. -/
theorem prime_supported_cubic_factor {p : ℕ} [Fact p.Prime] (large : 5 ≤ p)
    {x y t : ℤ} (sum : x+y=4) (square : x+4*y=(p:ℤ)*t)
    (f : (x1FunctionField p)ˣ) (ord : HeckeRelation.OpenDivisible p 3 f)
    (off : ∀ n>0, ¬p∣n → Fourier.pattern p 3 (.ofMul f) n=0) :
    let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    let u := rationalFunction p odd (cubicExponents x y) (cubic_lattice large sum square)
    ∃ i < 3, ∃ c : ℚ, c ≠ 0 ∧ ∃ h : (x1FunctionField p)ˣ,
      f.val = (c : x1FunctionField p)*u.val^i*h.val^3 := by
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  apply supported_yang_factor large (Or.inr rfl) odd f ord off
  · intro i
    by_cases a : i=1 <;> by_cases b : i=2 <;> simp [cubicExponents,a,b]
  · have order := cubic_infinity_order large odd sum square
    have nd : ¬(3:ℤ) ∣ (p:ℤ) := by
      exact_mod_cast (Nat.prime_three.coprime_iff_not_dvd.mp
        ((Nat.coprime_primes Nat.prime_three (Fact.out : p.Prime)).mpr (by omega)))
    omega

/-- Dj1 at all primes ℓ ≠ p. The rational modular unit is a power of u⋆
at two and of the cubic Yang unit at three. Its exponent can always be
chosen in the range 0 ≤ i < ℓ. -/
theorem prime_supported_unit_factor {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (large : 5 ≤ p) (different : ℓ ≠ p) (f : (x1FunctionField p)ˣ)
    (ord : HeckeRelation.OpenDivisible p ℓ f)
    (off : ∀ n>0, ¬p∣n → Fourier.pattern p ℓ (.ofMul f) n=0) :
    ∃ u : (x1FunctionField p)ˣ,
      (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) →
        w.ord (rationalFunctionHom (x1FunctionField p) u.val) = 0) ∧
      ∃ i < ℓ, ∃ c : ℚ, c ≠ 0 ∧ ∃ h : (x1FunctionField p)ˣ,
        f.val = (c : x1FunctionField p)*u.val^i*h.val^ℓ := by
  have prime := (Fact.out : ℓ.Prime)
  by_cases big : 5 ≤ ℓ
  · obtain ⟨h,c,hc,fac⟩ := prime_supported_rational_radical large big different f ord off
    refine ⟨1, fun w _ ↦ ?_, 0, prime.pos, c, hc, h, ?_⟩
    · rw [Units.val_one, map_one, Place.ord_one]
    · simpa only [pow_zero,mul_one] using fac
  have small : ℓ = 2 ∨ ℓ = 3 := by
    have lo := prime.two_le
    have four : ℓ ≠ 4 := fun e ↦ (by decide : ¬ Nat.Prime 4) (e ▸ prime)
    omega
  let odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases small with rfl | rfl
  · exact ⟨_, rationalFunction_open_unit p odd starExponent (star_lattice large),
      prime_supported_star_factor large f ord off⟩
  · obtain ⟨x,y,t,sum,square,_⟩ := cubic_pair large
    exact ⟨_, rationalFunction_open_unit p odd (cubicExponents x y) (cubic_lattice large sum square),
      prime_supported_cubic_factor large sum square f ord off⟩

end OggCES.J1.PrincipalCharacter
