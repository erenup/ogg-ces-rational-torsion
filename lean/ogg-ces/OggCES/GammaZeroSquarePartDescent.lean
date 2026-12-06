import OggCES.GammaZeroReducedCuspAction
import OggCES.GammaZeroTernaryCuspidalDescent

/-! # Cuspidal descent using only the largest square dividing the level -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open AlgebraicCurve ModularCurve

private theorem gcd_dvd_square_root {N R S : ℕ} [NeZero N] (shape : N = R^2*S)
    (free : Squarefree S) {a : ℕ} (div : a ∣ N) : Nat.gcd a (N/a) ∣ R := by
  let g := Nat.gcd a (N/a)
  have hR : R ≠ 0 := fun hz => NeZero.ne N (by simp [shape, hz])
  have ha := Nat.pos_of_dvd_of_pos div (NeZero.pos N)
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  have square : g^2 ∣ N := by
    simpa only [pow_two, Nat.mul_div_cancel' div] using
      Nat.mul_dvd_mul (Nat.gcd_dvd_left a (N/a)) (Nat.gcd_dvd_right a (N/a))
  apply (Nat.factorization_le_iff_dvd hg hR).mp
  intro p
  have bound := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hg) (NeZero.ne N)).mpr square p
  rw [shape, Nat.factorization_mul (pow_ne_zero 2 hR) free.ne_zero] at bound
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply] at bound
  have one := free.natFactorization_le_one p
  omega

/-- At N = R² S with S squarefree, φ(R) kills the obstruction for a rational
geometric cuspidal class to have a rational cuspidal divisor representative.
R and S are allowed to share prime factors. -/
theorem square_part_totient_nsmul_mem (N R S : ℕ) [NeZero N] (shape : N = R^2*S)
    (free : Squarefree S) (x : rationalJZero N) (hx : x ∈ geometricCuspidalPoints N) :
    R.totient • x ∈ rationalCuspidalPoints N := by
  let : NeZero R := ⟨fun hz => NeZero.ne N (by simp [shape, hz])⟩
  have div : R ∣ N := by rw [shape, pow_two]; exact (dvd_mul_right R R).trans (dvd_mul_right _ _)
  let χ := (ZMod.unitsMap div).comp (OggCES.J1.Cuspidal.cuspDeterminant N)
  have surj : Function.Surjective χ := (ZMod.unitsMap_surjective div).comp (OggCES.J1.Cuspidal.cuspDeterminant_surjective N)
  rw [geometricCuspidalPoints_eq_geometricClasses] at hx
  obtain ⟨D, hd, repr⟩ := hx
  change Pic0.mk D = x.val at repr
  have fixedJ (σ : Gal((AlgebraicClosure ℚ)/ℚ)) :
      arithmeticGalois (modularFunctionFieldFull N) σ • CharPModel.jBar N = CharPModel.jBar N := by
    apply Subtype.ext
    rw [coe_arithmeticGalois_smul, Cuspidal.jBar_series]
    exact map_jqModC (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)
  obtain ⟨B, supported, invariant, rep⟩ := OggCES.exists_invariant_cuspidal_multiple
    (CharPModel.jBar N) (arithmeticGalois (modularFunctionFieldFull N)) χ surj fixedJ
    (fun eqn v hv => Cuspidal.pole_action_eq_of_reduced_determinant N div
      (fun _ da => gcd_dvd_square_root shape free da) eqn v hv) D hd
    (fun σ => by rw [repr]; exact x.property σ)
  apply (mem_rationalCuspidalPoints_iff_invariant_representative N _).mpr
  refine ⟨B, ⟨supported, invariant⟩, ?_⟩
  change Pic0.mk B = R.totient • x.val
  simpa only [ZMod.card_units_eq_totient, repr] using rep

/-- At every level the three-part of φ(R), for R² the largest square divisor
of N, already annihilates C_N(ℚ)/C(N). -/
theorem three_part_square_root_totient_nsmul_mem (N R S : ℕ) [NeZero N] (shape : N = R^2*S)
    (free : Squarefree S) (x : rationalJZero N) (hx : x ∈ geometricCuspidalPoints N) :
    (3 ^ R.totient.factorization 3) • x ∈ rationalCuspidalPoints N := by
  have rpos : 0 < R := Nat.pos_of_ne_zero fun hz => NeZero.ne N (by simp [shape, hz])
  refine OggCES.nsmul_mem_of_primary_containment (geometricCuspidalPoints N) (rationalCuspidalPoints N)
    (p := 3) (c := ordCompl[3] R.totient) (Nat.coprime_ordCompl Nat.prime_three (Nat.totient_pos.mpr rpos).ne')
    (rational_cuspidal_inclusions N).2 ?_ ?_ hx
  · intro y hy
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact square_part_totient_nsmul_mem N R S shape free y hy
  · intro r prime ne
    let : Fact r.Prime := ⟨prime⟩
    rw [(primary_equalities_away_three ne N).2]
    exact inf_le_left

/-- Every rational geometric cuspidal class is represented by a rational cuspidal
divisor whenever three does not divide φ(R) for the square part R² of N. -/
theorem cuspidal_groups_eq_of_square_part (N R S : ℕ) [NeZero N] (shape : N = R^2*S)
    (free : Squarefree S) (away : ¬3 ∣ R.totient) : geometricCuspidalPoints N = rationalCuspidalPoints N := by
  apply le_antisymm _ (rational_cuspidal_inclusions N).1
  intro x hx
  simpa only [Nat.factorization_eq_zero_of_not_dvd away, pow_zero, one_smul] using
    three_part_square_root_totient_nsmul_mem N R S shape free x hx

/-- A criterion directly on N: arbitrary powers of primes 2 mod 3 are
allowed; primes 1 mod 3 occur at most once, and the exponent of 3 is at most 3. -/
theorem cuspidal_groups_eq_without_split_prime_squares (N : ℕ) [NeZero N] (depth : ¬81 ∣ N)
    (split : ∀ q : ℕ, q.Prime → (q : ZMod 3) = 1 → ¬q^2 ∣ N) :
    geometricCuspidalPoints N = rationalCuspidalPoints N := by
  obtain ⟨S, R, shape, free⟩ := Nat.sq_mul_squarefree N
  have r2 : R^2 ∣ N := shape ▸ dvd_mul_right _ _
  have square {q : ℕ} (d : q ∣ R) : q^2 ∣ N := (pow_dvd_pow_of_dvd d 2).trans r2
  have noNine : ¬9 ∣ R := fun d => depth (square d)
  have inert (q : ℕ) (prime : q.Prime) (d : q ∣ R) (ne : q ≠ 3) : (q : ZMod 3) = 2 := by
    have unit : (q : ZMod 3) ≠ 0 := fun h => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      ((ZMod.natCast_eq_zero_iff q 3).mp h)).symm
    have noOne : (q : ZMod 3) ≠ 1 := fun eqn => split q prime eqn (square d)
    exact (by decide : ∀ t : ZMod 3, t ≠ 0 → t ≠ 1 → t = 2) _ unit noOne
  apply cuspidal_groups_eq_of_square_part N R S shape.symm free
  by_cases atThree : 3 ∣ R
  · obtain ⟨M, rfl⟩ := atThree
    have away : ¬3 ∣ M := fun d => noNine (Nat.mul_dvd_mul_left 3 d)
    have cop := Nat.prime_three.coprime_iff_not_dvd.mpr away
    have phi := (CubicDescent.inert_totient (K := M) (fun q prime d =>
      inert q prime (d.trans (dvd_mul_left _ _)) (fun eqn => away (eqn ▸ d)))).2
    rw [Nat.totient_mul cop, Nat.totient_prime Nat.prime_three]
    exact fun d => (Nat.prime_three.dvd_mul.mp d).elim (by decide) (Nat.prime_three.coprime_iff_not_dvd.mp phi.symm)
  · have phi := (CubicDescent.inert_totient (K := R) (fun q prime d => inert q prime d (fun eqn => atThree (eqn ▸ d)))).2
    exact Nat.prime_three.coprime_iff_not_dvd.mp phi.symm

end OggCES.J0.UpstreamModular
