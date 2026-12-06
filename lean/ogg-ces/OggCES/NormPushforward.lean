import OggCES.DegeneracyPullback
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! The norm formula for finite maps of Dedekind charts. Pushing each
closed point forward weights it by the degree of its residue field. -/

section
noncomputable section

namespace OggCES.J0.NormPushforward

open IsDedekindDomain WithZero UniqueFactorizationMonoid

section Absolute

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

def idealDivisor (I : Ideal R) : HeightOneSpectrum R →₀ ℤ := by
  classical
  exact Finsupp.ofSupportFinite (fun w ↦ (factorization I w.asIdeal : ℤ)) (by
    apply ((factorization I).support.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset
    intro w hw
    exact Finsupp.mem_support_iff.mpr fun e ↦ hw (by simp [e]))

@[simp] theorem idealDivisor_one : idealDivisor (1 : Ideal R) = 0 := by
  classical
  ext w
  change (factorization (1 : Ideal R) w.asIdeal : ℤ) = 0
  rw [factorization_one]
  rfl

@[simp] theorem idealDivisor_zero : idealDivisor (0 : Ideal R) = 0 := by
  classical
  ext w
  change (factorization (0 : Ideal R) w.asIdeal : ℤ) = 0
  rw [factorization_zero]; rfl

theorem idealDivisor_mul {I J : Ideal R} (ni : I ≠ 0) (nj : J ≠ 0) :
    idealDivisor (I*J) = idealDivisor I + idealDivisor J := by
  classical
  ext w
  change (factorization (I*J) w.asIdeal : ℤ) =
    (factorization I w.asIdeal : ℤ) + (factorization J w.asIdeal : ℤ)
  rw [factorization_mul ni nj, Finsupp.add_apply, Nat.cast_add]

theorem idealDivisor_pow (I : Ideal R) (n : ℕ) :
    idealDivisor (I^n) = n • idealDivisor I := by
  classical
  ext w
  change (factorization (I^n) w.asIdeal : ℤ) = n • (factorization I w.asIdeal : ℤ)
  simp only [factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]

theorem idealDivisor_prime (w : HeightOneSpectrum R) :
    idealDivisor w.asIdeal = Finsupp.single w 1 := by
  classical
  ext v
  change (factorization w.asIdeal v.asIdeal : ℤ) = _
  rw [factorization_eq_count,normalizedFactors_irreducible w.irreducible,normalize_eq]
  by_cases e : v = w
  · subst v; simp
  · have ne : v.asIdeal ≠ w.asIdeal := fun z ↦ e (HeightOneSpectrum.ext z)
    simp [e,ne]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def principal (x : K) (nx : x ≠ 0) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ -log (v.valuation K x)) (FourierDivisor.finite_nonzero_orders R K x nx)

theorem principal_congr {x y : K} (e : x = y) (hx : x ≠ 0) (hy : y ≠ 0) :
    principal (R := R) x hx = principal (R := R) y hy := by subst y; rfl

theorem principal_integral (a : R) (ha : a ≠ 0) :
    principal (R := R) (algebraMap R K a) (by simpa using (IsFractionRing.injective R K).ne ha) =
      idealDivisor (Ideal.span {a}) := by
  classical
  ext v
  change -log (v.valuation K (algebraMap R K a)) = (factorization _ _ : ℤ)
  simp only [HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha,
    WithZero.log_exp,neg_neg,HeightOneSpectrum.factorization_eq_multiplicity
      (by simpa [Ideal.span_singleton_eq_bot] using ha : Ideal.span {a} ≠ ⊥)]

theorem principal_div (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    principal (R := R) (a/b) (div_ne_zero ha hb) = principal (R := R) a ha - principal (R := R) b hb := by
  ext v
  change -log (v.valuation K (a/b)) = -log (v.valuation K a) - -log (v.valuation K b)
  rw [map_div₀,log_div ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)]
  abel

end Absolute

section Relative

variable (R S : Type*) [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

def pushDivisor : (HeightOneSpectrum S →₀ ℤ) →+ (HeightOneSpectrum R →₀ ℤ) :=
  Finsupp.liftAddHom fun w ↦ (Finsupp.singleAddHom (w.under R)).comp
    (AddMonoidHom.mulLeft (w.asIdeal.inertiaDeg R : ℤ))

omit [Module.IsTorsionFree R S] in
@[simp] theorem push_single (w : HeightOneSpectrum S) (n : ℤ) :
    pushDivisor R S (Finsupp.single w n) = Finsupp.single (w.under R) ((w.asIdeal.inertiaDeg R : ℤ) * n) := by
  simp [pushDivisor]

variable [PerfectField (FractionRing R)]

theorem relNorm_divisor (I : Ideal S) :
    idealDivisor (Ideal.relNorm R I) = pushDivisor R S (idealDivisor I) := by
  classical
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [map_zero,idealDivisor_zero,idealDivisor_zero,map_zero]
  | h₂ a ha => rw [isUnit_iff_eq_one.mp ha,map_one,idealDivisor_one,idealDivisor_one,map_zero]
  | h₃ a p na hp ih =>
    let w : HeightOneSpectrum S := ⟨p,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
    let : w.asIdeal.LiesOver (w.under R).asIdeal := ⟨rfl⟩
    let : w.asIdeal.IsMaximal := w.isMaximal
    let : (w.under R).asIdeal.IsMaximal := (w.under R).isMaximal
    have rel : Ideal.relNorm R p = (w.under R).asIdeal ^ w.asIdeal.inertiaDeg R := by
      exact Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under R).asIdeal
    have np : Ideal.relNorm R p ≠ 0 := fun z ↦ hp.ne_zero (Ideal.relNorm_eq_bot_iff.mp z)
    have nz : Ideal.relNorm R a ≠ 0 := fun z ↦ na (Ideal.relNorm_eq_bot_iff.mp z)
    rw [map_mul,idealDivisor_mul np nz,idealDivisor_mul hp.ne_zero na,map_add,ih,rel,
      idealDivisor_pow,idealDivisor_prime (w.under R),show idealDivisor p = _ from idealDivisor_prime w,
      push_single,mul_one,Finsupp.smul_single,nsmul_eq_mul,mul_one]

variable (K L : Type*) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]

/-- The principal divisor of the field norm is the residue-degree-weighted
pushforward of the principal divisor of the original rational function. -/
theorem norm_principal (x : L) (nx : x ≠ 0) :
    principal (R := R) (Algebra.norm K x) (Algebra.norm_ne_zero_iff.mpr nx) =
      pushDivisor R S (principal (R := S) x nx) := by
  have integral (a : S) (ha : a ≠ 0) :
      principal (R := R) (Algebra.norm K (algebraMap S L a))
        (Algebra.norm_ne_zero_iff.mpr (by simpa using (IsFractionRing.injective S L).ne ha)) =
        pushDivisor R S (principal (R := S) (algebraMap S L a)
          (by simpa using (IsFractionRing.injective S L).ne ha)) := by
    have hNorm : Algebra.intNorm R S a ≠ 0 := fun e ↦ ha (Algebra.intNorm_eq_zero.mp e)
    have nz : algebraMap R K (Algebra.intNorm R S a) ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hNorm
    rw [principal_congr (Algebra.algebraMap_intNorm (K := K) (L := L) a).symm _ nz,principal_integral _ hNorm,principal_integral _ ha,
      ← Ideal.relNorm_singleton,relNorm_divisor]
  obtain ⟨a,b,nb,ex⟩ := IsFractionRing.div_surjective S x
  have ha : a ≠ 0 := fun z ↦ nx (by simpa [z] using ex.symm)
  have hb := mem_nonZeroDivisors_iff_ne_zero.mp nb
  have za : algebraMap S L a ≠ 0 := by simpa using (IsFractionRing.injective S L).ne ha
  have zb : algebraMap S L b ≠ 0 := by simpa using (IsFractionRing.injective S L).ne hb
  subst x
  have e (u v : L) : Algebra.norm K (u/v) = Algebra.norm K u / Algebra.norm K v := by
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,div_eq_mul_inv]
  rw [principal_congr (e _ _) _ (div_ne_zero (Algebra.norm_ne_zero_iff.mpr za) (Algebra.norm_ne_zero_iff.mpr zb)),
    principal_div _ _ (Algebra.norm_ne_zero_iff.mpr za) (Algebra.norm_ne_zero_iff.mpr zb),
    principal_div _ _ za zb,map_sub,integral a ha,integral b hb]

omit [PerfectField (FractionRing R)] in
theorem norm_principal_charZero [CharZero R] (x : L) (nx : x ≠ 0) :
    principal (R := R) (Algebra.norm K x) (Algebra.norm_ne_zero_iff.mpr nx) =
      pushDivisor R S (principal (R := S) x nx) := by
  let : CharZero (FractionRing R) := charZero_of_injective_ringHom (f := algebraMap R (FractionRing R))
    (IsFractionRing.injective R _)
  exact norm_principal R S K L x nx

end Relative

end OggCES.J0.NormPushforward
