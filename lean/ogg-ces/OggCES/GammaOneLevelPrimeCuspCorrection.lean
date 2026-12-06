import OggCES.GammaOneLevelPrimeUnitPatterns

/-! # Correcting the infinity order without changing the mod-p Fourier pattern -/

noncomputable section
namespace OggCES.J1.Yang
open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F
local notation "P" => Fourier.pattern p p

/-- The powered Yang factor with label one has zero pattern and its infinity
order is six modulo p. Its powers therefore adjust the order arbitrarily. -/
theorem exists_unit_adjusting_infinity (large : 5 ≤ p) (u : Fˣ)
    (unit : ∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι u.val) = 0) (a : ℤ) :
    ∃ v : Fˣ, (∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → w.ord (ι v.val) = 0) ∧
      P (.ofMul v) = P (.ofMul u) ∧ (p : ℤ) ∣ a-(infinityPlace p).ord (ι v.val) := by
  have hp := (Fact.out : p.Prime)
  have odd := hp.odd_of_ne_two (by omega)
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  let B := rationalFunction p odd (singlePower p 1) (singlePower_lattice one)
  let ord := geometricOrderHom (N := p) (infinityPlace p)
  have Bo : ord (.ofMul B) = bernoulliNumerator p 1 :=
    (rationalFunction_infinityOrder odd (singlePower p 1) (singlePower_lattice one)).trans (singlePower_infinityOrder one)
  have Bu : ∀ w : GeometricPlace p, 0 ≤ w.ord (geometricJ p) → geometricOrderHom w (.ofMul B) = 0 :=
    rationalFunction_open_unit p odd (singlePower p 1) (singlePower_lattice one)
  have BP : P (.ofMul B) = 0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change P (.ofMul (rationalFunction p odd (singlePower p 1) (singlePower_lattice one))) (n+1) = 0
      rw [rationalFunction_pattern_at p p odd _ _ (Nat.succ_pos n)]
      simp [singlePower]
  have six : (6 : ZMod p) ≠ 0 := by
    have h2 := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2≠p by omega)
    have h3 := (Nat.coprime_primes Nat.prime_three hp).mpr (show 3≠p by omega)
    exact fun h => hp.coprime_iff_not_dvd.mp (h2.mul_left h3).symm ((ZMod.natCast_eq_zero_iff 6 p).mp h)
  have lead : (ord (.ofMul B) : ZMod p) = 6 := by rw [Bo]; simp [bernoulliNumerator]
  let t : ZMod p := ((a : ZMod p) - ord (.ofMul u))/6
  refine ⟨u*B^t.val,fun w hw => ?_,?_,?_⟩
  · change geometricOrderHom w (.ofMul (u*B^t.val)) = 0
    rw [ofMul_mul,ofMul_pow,map_add,map_nsmul,Bu w hw,smul_zero,add_zero]
    exact unit w hw
  · rw [ofMul_mul,ofMul_pow,map_add,map_nsmul,BP,smul_zero,add_zero]
  · change (p : ℤ) ∣ a-ord (.ofMul (u*B^t.val))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [ofMul_mul,ofMul_pow,map_add,map_nsmul,nsmul_eq_mul]
    push_cast
    rw [lead,ZMod.natCast_zmod_val,show t*6 = _ from div_mul_cancel₀ ((a : ZMod p)-ord (.ofMul u)) six]
    ring

end OggCES.J1.Yang

