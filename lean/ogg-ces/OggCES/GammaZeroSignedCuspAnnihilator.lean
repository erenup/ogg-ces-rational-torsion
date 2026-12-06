import OggCES.GammaZeroDeltaCuspDivisors
import UnifiedTheoremA
import Theorems.Thm_ModularCurve_ord_cuspInftyBar_coeffEmb_jq

/-! # A signed discriminant annihilator for squarefree rational cuspidal classes -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "A" => Cuspidal.rationalDivisors N
local notation "j" => CharPModel.jBar N

private def evalDivisor (v : Place C E) : A →+ ℤ where
  toFun D := D.val.val v
  map_zero' := rfl
  map_add' _ _ := rfl

private def signedOrder (e : ℕ → Bool) (v : Place C E) : ℤ :=
  ∑ d : N.divisors, divisorSign e d * v.ord (geometricCoordinate N (divisorDvd N d))

private theorem weighted_toggle (e : ℕ → Bool) (p : exactPrimes N) (f : N.divisors → ℤ) :
    (∑ d : N.divisors, divisorSign e d * f (toggleDivisor N p d)) =
      primeSign e p * ∑ d : N.divisors, divisorSign e d * f d := by
  let t := toggleDivisorEquiv N p
  calc
    _ = ∑ d, divisorSign e (toggleDivisor N p (t d)) * f (t d) := by
      simp only [t, show ∀ d, toggleDivisorEquiv N p d = toggleDivisor N p d from fun _ => rfl, toggleDivisor_twice]
    _ = ∑ d, divisorSign e (toggleDivisor N p d) * f d := t.sum_comp (fun d => divisorSign e (toggleDivisor N p d)*f d)
    _ = _ := by simp only [divisorSign_toggle, Finset.mul_sum, mul_assoc]

private theorem signedOrder_move (e : ℕ → Bool) (p : exactPrimes N) (v : Place C E) :
    signedOrder N e (pointAction N p • v) = primeSign e p * signedOrder N e v := by
  have order (d : N.divisors) : (pointAction N p • v).ord (geometricCoordinate N (divisorDvd N d)) =
      v.ord (geometricCoordinate N (divisorDvd N (toggleDivisor N p d))) := by
    have h := SemilinearAut.ord_smul (pointAction N p) v (pointAction N p • geometricCoordinate N (divisorDvd N d))
    rw [← mul_smul, pointAction_square, one_smul] at h
    exact h.trans (congrArg v.ord (pointAction_coordinate N p _))
  dsimp only [signedOrder]
  simp_rw [order]
  exact weighted_toggle N e p (fun d : N.divisors => v.ord (geometricCoordinate N (divisorDvd N d)))

private theorem sign_value (e : ℕ → Bool) (p : exactPrimes N) (B : A) (v : Place C E) :
    (OggCES.signHom A (e p.val) B).val.val v = primeSign e p * B.val.val v := by
  cases h : e p.val <;> simp [OggCES.signHom, primeSign, h]

/-- For nontrivial signs there is a rational principal cuspidal divisor with
those signs whose coefficient at infinity is the negative signed Euler product. -/
theorem signed_discriminant_divisor_from (level : Squarefree N) (e : ℕ → Bool)
    (negative : ∃ p ∈ N.primeFactors, e p = false)
    (D : N.divisors → A) (zero : ∀ d, rationalDivisorClass N (D d) = 0)
    (order : ∀ d (v : Place C E), v.ord j < 0 →
      (D d).val.val v = v.ord (geometricCoordinate N (divisorDvd N d)) - v.ord j) :
    ∃ B : OggCES.jointSignSubgroup (divisorOperator N) (fun p => e p.val),
      B.val = (∑ d : N.divisors, divisorSign e d • D d) ∧ rationalDivisorClass N B.val = 0 ∧
      B.val.val.val (cuspInftyBar N) = -(∏ p ∈ N.primeFactors, (1 + primeSign e p * (p : ℤ))) := by
  classical
  let B : A := ∑ d : N.divisors, divisorSign e d • D d
  obtain ⟨p, hp, neg⟩ := negative
  have total : (∑ d : N.divisors, divisorSign e d) = 0 := (squarefree_divisor_sign_sums N level e).1.trans
    (Finset.prod_eq_zero hp (by simp [primeSign, neg]))
  have value (v : Place C E) (pole : v.ord j < 0) : B.val.val v = signedOrder N e v := by
    change evalDivisor N v B = _
    dsimp only [B]
    rw [map_sum]
    simp only [map_zsmul, zsmul_eq_mul]
    change (∑ d : N.divisors, divisorSign e d * (D d).val.val v) = _
    simp_rw [fun d => order d v pole, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, total, zero_mul, sub_zero]
    rfl
  have move (q : exactPrimes N) (v : Place C E) :
      B.val.val (pointAction N q • v) = primeSign e q * B.val.val v := by
    by_cases reg : 0 ≤ v.ord j
    · rw [B.property.1 _ ((pointAction_open_iff N q v).mpr reg), B.property.1 _ reg, mul_zero]
    · have pole := lt_of_not_ge reg
      rw [value _ (lt_of_not_ge (fun h => reg ((pointAction_open_iff N q v).mp h))), value _ pole, signedOrder_move]
  have signs : B ∈ OggCES.jointSignSubgroup (divisorOperator N) (fun q => e q.val) := by
    intro q
    apply Subtype.ext
    apply Subtype.ext
    apply Finsupp.ext
    intro v
    obtain ⟨t, rfl⟩ := (MulAction.surjective (pointAction N q)) v
    change (pointAction N q • B.val.val) (pointAction N q • t) = (OggCES.signHom A (e q.val) B).val.val _
    rw [SemilinearAut.divisor_smul_apply_smul, sign_value, move, ← mul_assoc, primeSign_square, one_mul]
  refine ⟨⟨B, signs⟩, rfl, ?_, ?_⟩
  · change rationalDivisorClass N (∑ d : N.divisors, divisorSign e d • D d) = 0
    simp only [map_sum, map_zsmul, zero, smul_zero, Finset.sum_const_zero]
  · change B.val.val (cuspInftyBar N) = _
    have pole : (cuspInftyBar N).ord j < 0 := by
      rw [show (cuspInftyBar N).ord j = -1 from ord_cuspInftyBar_coeffEmb_jq N]
      decide
    have atCoord (d : N.divisors) : (cuspInftyBar N).ord (geometricCoordinate N (divisorDvd N d)) = -(d.val : ℤ) := by
      let : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos (divisorDvd N d) (NeZero.pos N)).ne'⟩
      exact ord_cuspInftyBar_coeffEmb_qExpand N d (divisorDvd N d)
    rw [value _ pole, signedOrder]
    simp_rw [atCoord, mul_neg, Finset.sum_neg_distrib, (squarefree_divisor_sign_sums N level e).2]

/-- For nontrivial signs there is a rational principal cuspidal divisor with
those signs whose coefficient at infinity is the negative signed Euler product. -/
theorem signed_discriminant_divisor (level : Squarefree N) (e : ℕ → Bool)
    (negative : ∃ p ∈ N.primeFactors, e p = false) :
    ∃ B : OggCES.jointSignSubgroup (divisorOperator N) (fun p => e p.val),
      rationalDivisorClass N B.val = 0 ∧
      B.val.val.val (cuspInftyBar N) = -(∏ p ∈ N.primeFactors, (1 + primeSign e p * (p : ℤ))) := by
  choose D zero order using exists_delta_divisor N
  obtain ⟨B, _, hb⟩ := signed_discriminant_divisor_from N level e negative D zero order
  exact ⟨B, hb⟩

/-- Integer evaluations of two elements in a cyclic additive group give the same cross product. -/
theorem cyclic_evaluation_cross {G : Type*} [AddCommGroup G] [IsAddCyclic G] (l : G →+ ℤ) (a b : G) :
    l a • b = l b • a := by
  obtain ⟨u, spans⟩ := IsAddCyclic.exists_generator (α := G)
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (spans a)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (spans b)
  simp only [map_zsmul, zsmul_eq_mul, ← mul_smul]
  simp only [Int.cast_id]
  congr 1
  ac_rfl

/-- On each odd-order rational cuspidal sign component at squarefree level,
the signed product ∏(1+εₚp) annihilates every class. -/
theorem signed_cuspidal_annihilator (level : Squarefree N) (e : ℕ → Bool) (x : rationalJZero N)
    (cusp : x ∈ rationalCuspidalPoints N) {m : ℕ} (odd : Odd m) (kill : m • x = 0)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val)) :
    (∏ p ∈ N.primeFactors, (1 + primeSign e p * (p : ℤ))) • x = 0 := by
  classical
  by_cases negative : ∃ p ∈ N.primeFactors, e p = false
  · obtain ⟨B, zero, coeff⟩ := signed_discriminant_divisor N level e negative
    obtain ⟨D, rep⟩ := signed_representative N (fun p => e p.val) x cusp odd kill signs
    let S := OggCES.jointSignSubgroup (divisorOperator N) (fun p : exactPrimes N => e p.val)
    let : IsAddCyclic S := signed_divisors_cyclic N level _
    let l := (evalDivisor N (cuspInftyBar N)).comp S.subtype
    let f := (rationalDivisorClass N).comp S.subtype
    let U : ℤ := ∏ p ∈ N.primeFactors, (1 + primeSign e p * (p : ℤ))
    have cB : l B = -U := coeff
    have cD : f D = x := rep
    have fB : f B = 0 := zero
    have linear : l B • f D = l D • f B := by
      calc
        _ = f (l B • D) := (map_zsmul f _ _).symm
        _ = f (l D • B) := congrArg f (cyclic_evaluation_cross (G := ↥S) l B D)
        _ = _ := map_zsmul f _ _
    have scaled : (-U) • x = (0 : rationalJZero N) :=
      ((congrArg₂ (fun (a : ℤ) (z : rationalJZero N) => a • z) cB cD).symm.trans linear).trans
        ((congrArg (fun z : rationalJZero N => l D • z) fB).trans (smul_zero (l D)))
    exact neg_eq_zero.mp ((neg_smul U x).symm.trans scaled)
  · have fixed (p : exactPrimes N) : rationalOperator N p x = x := by
      have eqn : e p.val = true := by
        cases h : e p.val
        · exact (negative ⟨p, (Finset.mem_filter.mp p.property).1, h⟩).elim
        · rfl
      simpa only [eqn, OggCES.signHom, if_true, AddMonoidHom.id_apply] using signs p
    rw [fixed_cuspidal_odd_eq_zero N level x cusp odd kill fixed, smul_zero]

/-- A nonzero three-primary cuspidal sign component forces a level prime
p with 3 dividing 1+εₚp. -/
theorem exists_prime_of_signed_three_cusp (level : Squarefree N) (e : ℕ → Bool) (x : rationalJZero N)
    (cusp : x ∈ rationalCuspidalPoints N) (primary : x ∈ AddCommGroup.primaryComponent (rationalJZero N) 3)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val)) (nz : x ≠ 0) :
    ∃ p ∈ N.primeFactors, (3 : ℤ) ∣ 1 + primeSign e p * (p : ℤ) := by
  obtain ⟨k, killed⟩ := primary
  have ann := signed_cuspidal_annihilator N level e x cusp
    (show Odd (3^k : ℕ) from (show Odd (3 : ℕ) by decide).pow) killed signs
  have order := addOrderOf_dvd_iff_zsmul_eq_zero.mpr ann
  obtain ⟨a, _, eqn⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (addOrderOf_dvd_of_nsmul_eq_zero killed)
  have dp : 3 ∣ addOrderOf x := by
    cases a with
    | zero => exact (nz (AddMonoid.addOrderOf_eq_one_iff.mp (eqn.trans (pow_zero 3)))).elim
    | succ b => rw [eqn]; exact dvd_pow_self 3 (Nat.succ_ne_zero b)
  have prod := (show (3 : ℤ) ∣ (addOrderOf x : ℤ) by exact_mod_cast dp).trans order
  exact (Int.prime_three.dvd_finsetProd_iff _).mp prod

/-- At every prime ℓ ≥ 5 the signed product bounds all rational ℓ-primary
points, using the unconditional large-prime part of Theorem A. -/
theorem signed_rational_primary_annihilator {ℓ : ℕ} [Fact ℓ.Prime] (large : 5 ≤ ℓ)
    (level : Squarefree N) (e : ℕ → Bool) (x : rationalJZero N)
    (primary : x ∈ AddCommGroup.primaryComponent (rationalJZero N) ℓ)
    (signs : x ∈ OggCES.jointSignSubgroup (rationalOperator N) (fun p => e p.val)) :
    (∏ p ∈ N.primeFactors, (1 + primeSign e p * (p : ℤ))) • x = 0 := by
  obtain ⟨k, kill⟩ := primary
  have equalities := three_primary large N
  have both : x ∈ rationalCuspidalPoints N ⊓ AddCommGroup.primaryComponent (rationalJZero N) ℓ := by
    rw [← equalities.2, ← equalities.1]
    exact ⟨(AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨ℓ^k, pow_pos (by omega) _, kill⟩), k, kill⟩
  exact signed_cuspidal_annihilator N level e x both.1 ((Fact.out : ℓ.Prime).odd_of_ne_two (by omega)).pow kill signs

end OggCES.J0.AtkinLehnerSigns

