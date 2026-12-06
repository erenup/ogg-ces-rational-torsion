import OggCES.GammaOneHeckeCharpolyPrimary
import OggCES.GammaOneResidualHeckeEigenvalues

/-! # Testing a residual torsion character against the characteristic polynomial of Tᵣ -/

noncomputable section
namespace OggCES.J1.Cuspidal
open ModularCurve Polynomial

/-- The unique integral lift of the characteristic polynomial on S₂(Γ₁(M)). -/
def cuspHeckePolynomial (M : ℕ) [NeZero M] {r : ℕ} (prime : r.Prime) (away : ¬r ∣ M) : ℤ[X] :=
  (exists_cusp_hecke_charpoly_kills_primary M 2 r prime away).choose

theorem cuspHeckePolynomial_spec (M : ℕ) [NeZero M] {r : ℕ} (prime : r.Prime) (away : ¬r ∣ M) :
    letI := CuspForm.finiteDimensional_Gamma1 M 2
    (cuspHeckePolynomial M prime away).Monic ∧
      (cuspHeckePolynomial M prime away).map (algebraMap ℤ ℂ) = (CuspForm.heckeTLinOne 2 prime away).charpoly := by
  have h := (exists_cusp_hecke_charpoly_kills_primary M 2 r prime away).choose_spec
  exact ⟨h.1, h.2.1⟩

theorem cuspHeckePolynomial_kills_primary (M p : ℕ) [NeZero M] [Fact p.Prime] {r : ℕ}
    (prime : r.Prime) (away : ¬r ∣ M) (n : ℕ) (z : JOne M) (killed : p^n • z = 0) :
    aeval (heckeOperatorOneBar M ⟨r, prime⟩) (cuspHeckePolynomial M prime away ^ 2) • z = 0 := by
  obtain ⟨Q, _, cusp, nil⟩ := exists_cusp_hecke_charpoly_kills_primary M p r prime away
  have same : cuspHeckePolynomial M prime away = Q := Polynomial.map_injective (algebraMap ℤ ℂ)
    (Int.cast_injective (α := ℂ)) ((cuspHeckePolynomial_spec M prime away).2.trans cusp.symm)
  rw [same]
  exact nil n z killed

variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Cayley–Hamilton on the Tate module descends through the rational primary
subgroup and its actual quotient by rational cusp differences. -/
theorem cuspHeckePolynomial_kills_level_quotient {r : ℕ} [Fact r.Prime] (good : r.Coprime p)
    (y : levelPrimaryQuotient p) :
    aeval (levelQuotientHecke p good).toIntLinearMap
      (cuspHeckePolynomial p Fact.out ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good) ^ 2) y = 0 := by
  let r' : Nat.Primes := ⟨r, Fact.out⟩
  let S := (levelPrimaryHecke p r').toIntLinearMap
  let T := heckeOperatorOneBar p r'
  let U := (levelQuotientHecke p good).toIntLinearMap
  let P := cuspHeckePolynomial p (Fact.out : r.Prime) ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good)
  let A := AddCommGroup.primaryComponent (rationalJOne p) p
  let incl : A →+ JOne p := (rationalJOne p).subtype.comp A.subtype
  have inj : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  let q := levelPrimaryClass p
  obtain ⟨x, rfl⟩ := levelPrimaryClass_surjective p y
  have geom (v : A) : incl (S • v) = T • incl v := rfl
  have quot (v : A) : q (S • v) = U • q v := (levelQuotientHecke_class p good v).symm
  have kill : aeval S (P^2) • x = 0 := by
    apply inj
    rw [map_aeval_smul_of_intertwines incl S T geom, map_zero]
    obtain ⟨k, hk⟩ := x.property
    exact cuspHeckePolynomial_kills_primary p p (Fact.out : r.Prime)
      ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good) k (incl x) (congrArg (rationalJOne p).subtype hk)
  exact (map_aeval_smul_of_intertwines q S U quot (P^2) x).symm.trans (by rw [kill, map_zero])

/-- An order-p eigenclass forces its eigenvalue to be a root of the reduction
of the weight-two cusp-form characteristic polynomial. -/
theorem cuspHeckePolynomial_residual_root {r : ℕ} [Fact r.Prime] (good : r.Coprime p)
    (y : levelPrimaryQuotient p) (order : addOrderOf y = p) (c : ZMod p)
    (eigen : levelQuotientHecke p good y = c.val • y) :
    ((cuspHeckePolynomial p Fact.out ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good)).map
      (Int.castRingHom (ZMod p))).IsRoot c := by
  let T := (levelQuotientHecke p good).toIntLinearMap
  let Q := cuspHeckePolynomial p (Fact.out : r.Prime) ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good)
  let n : ℤ := c.val
  have eq : T • y = n • y := by
    change levelQuotientHecke p good y = n • y
    simpa only [n, natCast_zsmul] using eigen
  have ann : (Q.eval n)^2 • y = 0 := by
    rw [← eval_pow, ← aeval_smul_of_integer_eigenvalue T y n eq]
    exact cuspHeckePolynomial_kills_level_quotient p good y
  have div : (p : ℤ) ∣ (Q.eval n)^2 := order ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr ann
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  rw [Int.cast_pow, pow_two, mul_self_eq_zero] at zero
  change (Q.map (Int.castRingHom (ZMod p))).eval c = 0
  have residue : (Int.castRingHom (ZMod p)) n = c := by simp [n]
  rw [← residue, eval_map_apply]
  exact zero

/-- It suffices to find, separately for each nontrivial even diamond weight,
one good prime excluding the predicted eigenvalue on classical cusp forms. -/
theorem theoremB_of_cusp_hecke_polynomial_test (large : 5 ≤ p)
    (test : ∀ i : ℕ, 0 < i → i < p-1 → Even i →
      ∃ (r : ℕ) (prime : r.Prime) (good : r.Coprime p),
        ¬((cuspHeckePolynomial p prime (prime.coprime_iff_not_dvd.mp good)).map
          (Int.castRingHom (ZMod p))).IsRoot ((r : ZMod p) + (r : ZMod p)^i)) :
    AddCommGroup.torsion (rationalJOne p) = rationalCuspDifferences p := by
  apply (theoremB_iff_no_residual_hecke_eigensystem p large).mpr
  rintro ⟨i, pos, bound, even, y, _, ord, eigen⟩
  obtain ⟨r, prime, good, no⟩ := test i pos bound even
  let : Fact r.Prime := ⟨prime⟩
  exact no (cuspHeckePolynomial_residual_root p good y ord _ (eigen r good))

end OggCES.J1.Cuspidal
