module

public import OggCES.ArithmeticDiscPoles
public import OggCES.ClearingFormDenominator

/-! Reduction of Weierstrass fractions, local powers and denominator bounds
from the net order of a rational modular function on the punctured disk. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open Polynomial WithZero
open scoped Polynomial RatFunc Topology

variable {p : ℕ} [Fact p.Prime]

/-- Monic factors of a distinguished polynomial are distinguished. -/
theorem distinguished_of_monic_factor {R : Type*} [CommRing R] [IsLocalRing R]
    {A D : R[X]} (hA : A.IsDistinguishedAt (IsLocalRing.maximalIdeal R)) (hD : D.Monic)
    (dvd : D ∣ A) : D.IsDistinguishedAt (IsLocalRing.maximalIdeal R) := by
  let I := IsLocalRing.maximalIdeal R
  let e := Ideal.Quotient.mk I
  have div : D.map e ∣ (X : (R ⧸ I)[X])^A.natDegree := hA.map_eq_X_pow ▸ Polynomial.map_dvd e dvd
  obtain ⟨i,_,assoc⟩ := (dvd_prime_pow Polynomial.prime_X _).mp div
  have eqn := eq_of_monic_of_associated (hD.map e) (monic_X.pow i) assoc
  have degree := congrArg Polynomial.natDegree eqn
  rw [hD.natDegree_map,natDegree_X_pow] at degree
  refine ⟨⟨fun {k} hk ↦ ?_⟩,hD⟩
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have eqk := congrArg (fun f : (R ⧸ I)[X] ↦ f.coeff k) eqn
  simpa [e,Polynomial.coeff_X_pow,ne_of_lt (degree ▸ hk), (ne_of_lt (degree ▸ hk)).symm] using eqk

theorem strip_X {F : Type*} [Field F] (A : F[X]) (hA : A.Monic) :
    ∃ (a : ℕ) (P : F[X]), P.Monic ∧ P.coeff 0 ≠ 0 ∧ A = X^a * P := by
  obtain ⟨P,eqn,ndiv⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hA.ne_zero 0
  simp only [C_0,sub_zero] at eqn ndiv
  exact ⟨_,P,(monic_X.pow _).of_mul_monic_left (eqn ▸ hA),
    fun h ↦ ndiv (X_dvd_iff.mpr h),eqn⟩

theorem monic_lift {A : ℤ_[p][X]} (hA : A.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (f : ℚ_[p][X]) (mf : f.Monic) (dvd : f ∣ A.map (algebraMap ℤ_[p] ℚ_[p])) :
    ∃ P : ℤ_[p][X], P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      P.map (algebraMap ℤ_[p] ℚ_[p]) = f := by
  let e := algebraMap ℤ_[p] ℚ_[p]
  obtain ⟨P,eqn⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ_[p] hA.monic dvd
  have pe : P.map e = f := by simpa [mf.leadingCoeff,e] using eqn
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have mP := (inj.monic_map_iff).mpr (pe ▸ mf)
  exact ⟨P,distinguished_of_monic_factor hA mP ((Polynomial.map_dvd_map e inj mP).mp (pe ▸ dvd)),pe⟩

/-- The cross-multiplied reduced fraction after deleting the powers of q.
Coprimeness is checked over the p-adic field, hence survives every extension. -/
structure Reduction (A B : ℤ_[p][X]) where
  num : ℤ_[p][X]
  den : ℤ_[p][X]
  numOrder : ℕ
  denOrder : ℕ
  numDist : num.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  denDist : den.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  numZero : num.coeff 0 ≠ 0
  denZero : den.coeff 0 ≠ 0
  coprime : IsCoprime (num.map (algebraMap ℤ_[p] ℚ_[p])) (den.map (algebraMap ℤ_[p] ℚ_[p]))
  eqn : (X^numOrder * num) * B = A * (X^denOrder * den)

/-- Any two distinguished polynomials admit such a reduction, without a
coprimeness or nonzero constant-term hypothesis on the original pair. -/
def reduce (A B : ℤ_[p][X]) (hA : A.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hB : B.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) : Reduction A B := by
  classical
  apply Classical.choice
  let e := algebraMap ℤ_[p] ℚ_[p]
  let a := A.map e
  let b := B.map e
  have ma : a.Monic := hA.monic.map _
  have mb : b.Monic := hB.monic.map _
  let i := algebraMap ℚ_[p][X] (RatFunc ℚ_[p])
  let r := i a / i b
  have eqn : r.num * b = a * r.denom := (RatFunc.num_mul_eq_mul_denom_iff mb.ne_zero).mpr rfl
  have mon : r.num.Monic := mb.of_mul_monic_right (eqn ▸ ma.mul r.monic_denom)
  obtain ⟨u,P,mp,p0,ep⟩ := strip_X r.num mon
  obtain ⟨v,Q,mq,q0,eq⟩ := strip_X r.denom r.monic_denom
  have pd : P ∣ r.num := ep ▸ dvd_mul_left _ _
  have qd : Q ∣ r.denom := eq ▸ dvd_mul_left _ _
  obtain ⟨P',hp,pm⟩ := monic_lift hA P mp (pd.trans (RatFunc.num_div_dvd a mb.ne_zero))
  obtain ⟨Q',hq,qm⟩ := monic_lift hB Q mq (qd.trans (RatFunc.denom_div_dvd a b))
  refine ⟨⟨P',Q',u,v,hp,hq,?_,?_,?_,?_⟩⟩
  · intro h
    apply p0
    simp [← pm,h]
  · intro h
    apply q0
    simp [← qm,h]
  · rw [pm,qm]
    exact (r.isCoprime_num_denom.of_isCoprime_of_dvd_left pd).of_isCoprime_of_dvd_right qd
  · apply Polynomial.map_injective e (IsFractionRing.injective _ _)
    change P'.map e = P at pm
    change Q'.map e = Q at qm
    simp only [Polynomial.map_mul,Polynomial.map_pow,map_X,pm,qm,← ep,← eq]
    exact eqn


theorem Reduction.multiplicity_difference {A B : ℤ_[p][X]}
    (hA : A.Monic) (hB : B.Monic) (D : Reduction A B)
    {L : Type*} [Field L] (e : ℤ_[p] →+* L) {β : L} (nz : β ≠ 0) :
    ((D.num.map e).rootMultiplicity β : ℤ) - (D.den.map e).rootMultiplicity β =
      ((A.map e).rootMultiplicity β : ℤ) - (B.map e).rootMultiplicity β := by
  have eqn := congrArg (Polynomial.map e) D.eqn
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_X] at eqn
  have zero (k : ℕ) : (X^k : L[X]).rootMultiplicity β = 0 :=
    rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using pow_ne_zero k nz)
  have hz (k : ℕ) : (X^k : L[X]) ≠ 0 := (monic_X.pow k).ne_zero
  have neA := (hA.map e).ne_zero
  have neB := (hB.map e).ne_zero
  have neP := (D.numDist.monic.map e).ne_zero
  have neQ := (D.denDist.monic.map e).ne_zero
  have mult := congrArg (rootMultiplicity β) eqn
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (hz _) neP) neB),
    rootMultiplicity_mul (mul_ne_zero neA (mul_ne_zero (hz _) neQ)),
    rootMultiplicity_mul (mul_ne_zero (hz _) neP),rootMultiplicity_mul (mul_ne_zero (hz _) neQ),
    zero,zero] at mult
  omega

theorem Reduction.disjoint_roots {A B : ℤ_[p][X]} (D : Reduction A B)
    {L : Type*} [Field L] (e : ℚ_[p] →+* L) (β : L) :
    ¬ (((D.num.map (algebraMap ℤ_[p] ℚ_[p])).map e).IsRoot β ∧
       ((D.den.map (algebraMap ℤ_[p] ℚ_[p])).map e).IsRoot β) := by
  rintro ⟨ha,hb⟩
  have cp := (D.coprime.map (mapRingHom e)).map (evalRingHom β)
  change IsCoprime (((D.num.map _).map e).eval β) (((D.den.map _).map e).eval β) at cp
  rw [show ((D.num.map _).map e).eval β = 0 from ha, show ((D.den.map _).map e).eval β = 0 from hb] at cp
  simp at cp

def seriesReduction (a b : Weierstrass.Series p) (ha : a ≠ 0) (hb : b ≠ 0) :=
  reduce (Weierstrass.prepare a ha).poly (Weierstrass.prepare b hb).poly
    (Weierstrass.prepare a ha).distinguished (Weierstrass.prepare b hb).distinguished

theorem seriesGerm_valuation {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
    (a : Weierstrass.Series p) (ha : a ≠ 0) (β : L) (hb : ‖β‖ < 1) :
    DiscCenter.germValuation β (seriesGerm p L β hb a) =
      exp (-(((Weierstrass.prepare a ha).poly.map (coeffMap p L)).rootMultiplicity β : ℤ)) := by
  change DiscCenter.expNegOrder (meromorphicOrderAt (value p L a) β) = _
  rw [order_eq_rootMultiplicity p L ha hb,DiscCenter.expNegOrder_coe]

/-- The net disk order of a fraction equals the difference between the two
multiplicities in its reduced integral presentation. No root-support input. -/
theorem order_ratio {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] [NormedAlgebra ℚ_[p] L]
    (a b : Weierstrass.Series p) (ha : a ≠ 0) (hb : b ≠ 0) (β : L) (nz : β ≠ 0) (disc : ‖β‖ < 1) :
    let D := seriesReduction a b ha hb;
    -log (DiscCenter.germValuation β (seriesGerm p L β disc a / seriesGerm p L β disc b)) =
      ((D.num.map (coeffMap p L)).rootMultiplicity β : ℤ) - (D.den.map (coeffMap p L)).rootMultiplicity β := by
  dsimp only
  rw [map_div₀,seriesGerm_valuation a ha,seriesGerm_valuation b hb,
    WithZero.log_div exp_ne_zero exp_ne_zero,WithZero.log_exp,WithZero.log_exp,
    (seriesReduction a b ha hb).multiplicity_difference (Weierstrass.prepare a ha).distinguished.monic
      (Weierstrass.prepare b hb).distinguished.monic _ nz]
  omega


/-- The reduced pair belonging to one actual fraction. -/
def fractionReduction (z : (Weierstrass.Frac p)ˣ) :=
  seriesReduction (Weierstrass.num z) (Weierstrass.den z) (Weierstrass.num_ne z) (Weierstrass.den_ne z)

theorem fraction_order (z : (Weierstrass.Frac p)ˣ) (β : ℂ_[p]) (nz : β ≠ 0) (disc : ‖β‖ < 1) :
    let D := fractionReduction z;
    -log (DiscCenter.germValuation β (fracGerm p ℂ_[p] β disc z.val)) =
      ((D.num.map (coeffMap p ℂ_[p])).rootMultiplicity β : ℤ) - (D.den.map (coeffMap p ℂ_[p])).rootMultiplicity β := by
  have eqn : algebraMap _ (Weierstrass.Frac p) (Weierstrass.num z) /
      algebraMap _ (Weierstrass.Frac p) (Weierstrass.den z) = z.val :=
    (IsFractionRing.div_surjective (Weierstrass.Series p) z.val).choose_spec.choose_spec.2
  rw [← eqn,map_div₀,fracGerm_series,fracGerm_series]
  exact order_ratio _ _ (Weierstrass.num_ne z) (Weierstrass.den_ne z) β nz disc

private theorem completed_disjoint {A B : ℤ_[p][X]} (D : Reduction A B) (β : ℂ_[p]) :
    ¬ ((D.num.map (coeffMap p ℂ_[p])).IsRoot β ∧ (D.den.map (coeffMap p ℂ_[p])).IsRoot β) := by
  have mapEq : (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]) = coeffMap p ℂ_[p] := by
    ext x
    rfl
  simpa only [Polynomial.map_map,mapEq] using D.disjoint_roots (algebraMap ℚ_[p] ℂ_[p]) β

private theorem root_ne_zero {F : ℤ_[p][X]} (h₀ : F.coeff 0 ≠ 0) {β : ℂ_[p]}
    (root : (F.map (coeffMap p ℂ_[p])).IsRoot β) : β ≠ 0 := by
  rintro rfl
  apply h₀
  have inj : Function.Injective (coeffMap p ℂ_[p]) :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  apply inj
  simpa [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] using root

private theorem separate_multiplicities {A B : ℤ_[p][X]} (D : Reduction A B) {n : ℕ}
    (h : ∀ β : ℂ_[p], β ≠ 0 → ‖β‖ < 1 →
      (n : ℤ) ∣ ((D.num.map (coeffMap p ℂ_[p])).rootMultiplicity β : ℤ) -
        (D.den.map (coeffMap p ℂ_[p])).rootMultiplicity β) (β : ℂ_[p]) :
    n ∣ (D.num.map (coeffMap p ℂ_[p])).rootMultiplicity β ∧
    n ∣ (D.den.map (coeffMap p ℂ_[p])).rootMultiplicity β := by
  by_cases hp : (D.num.map (coeffMap p ℂ_[p])).IsRoot β
  · have hq : ¬ (D.den.map (coeffMap p ℂ_[p])).IsRoot β := fun hq ↦ completed_disjoint D β ⟨hp,hq⟩
    have zero := rootMultiplicity_eq_zero hq
    have k := h β (root_ne_zero D.numZero hp) (root_norm_lt_one p D.numDist hp)
    rw [zero,Nat.cast_zero,sub_zero] at k
    exact ⟨by exact_mod_cast k,zero ▸ dvd_zero _⟩
  · have zero := rootMultiplicity_eq_zero hp
    refine ⟨zero ▸ dvd_zero _,?_⟩
    by_cases hq : (D.den.map (coeffMap p ℂ_[p])).IsRoot β
    · have k := h β (root_ne_zero D.denZero hq) (root_norm_lt_one p D.denDist hq)
      rw [zero,Nat.cast_zero,zero_sub,dvd_neg] at k
      exact_mod_cast k
    · simp [rootMultiplicity_eq_zero hq]

private theorem power_of_completed_multiplicities {n : ℕ} (hn : 0 < n)
    (P : ℤ_[p][X]) (hp : P.Monic)
    (h : ∀ β : ℂ_[p], n ∣ (P.map (coeffMap p ℂ_[p])).rootMultiplicity β) :
    ∃ Q : ℤ_[p][X], Q.Monic ∧ Q^n = P := by
  apply Weierstrass.monic_power_of_rootMultiplicities (K := ℚ_[p]) (L := PadicAlgCl p) hn P hp
  intro a
  let e := algebraMap (PadicAlgCl p) ℂ_[p]
  rw [Polynomial.eq_rootMultiplicity_map e.injective a]
  have mapEq : e.comp ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p])) = coeffMap p ℂ_[p] := by
    ext x
    rfl
  simpa only [Polynomial.map_map,mapEq] using h (e a)

/-- Lifts of the two n-th powers in the reduced Weierstrass presentation. -/
structure RadicalPair {A B : ℤ_[p][X]} (D : Reduction A B) (n : ℕ) where
  num : ℤ_[p][X]
  den : ℤ_[p][X]
  numDist : num.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  denDist : den.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])
  numZero : num.coeff 0 ≠ 0
  denZero : den.coeff 0 ≠ 0
  numPow : num^n = D.num
  denPow : den^n = D.den

/-- A nonzero local fraction with n-divisible punctured-disk divisor
has an n-th power for both reduced distinguished factors, including all zero
and common-factor cancellations. -/
theorem exists_radical_pair (z : (Weierstrass.Frac p)ˣ) {n : ℕ} (hn : 0 < n)
    (divisor : ∀ β : ℂ_[p], β ≠ 0 → (hb : ‖β‖ < 1) →
      (n : ℤ) ∣ -log (DiscCenter.germValuation β (fracGerm p ℂ_[p] β hb z.val))) :
    Nonempty (RadicalPair (fractionReduction z) n) := by
  let D := fractionReduction z
  have both := separate_multiplicities D (n := n) (fun β nz hb ↦ (fraction_order z β nz hb) ▸ divisor β nz hb)
  obtain ⟨P,hP,ep⟩ := power_of_completed_multiplicities hn D.num D.numDist.monic (fun β ↦ (both β).1)
  obtain ⟨Q,hQ,eq⟩ := power_of_completed_multiplicities hn D.den D.denDist.monic (fun β ↦ (both β).2)
  have pd : P ∣ D.num := ep ▸ dvd_pow_self _ hn.ne'
  have qd : Q ∣ D.den := eq ▸ dvd_pow_self _ hn.ne'
  have zn (W : ℤ_[p][X]) : W.coeff 0 = 0 → (W^n).coeff 0 = 0 := by
    intro h
    rw [Polynomial.coeff_zero_eq_eval_zero,eval_pow,← Polynomial.coeff_zero_eq_eval_zero,h,zero_pow hn.ne']
  refine ⟨⟨P,Q,distinguished_of_monic_factor D.numDist hP pd,distinguished_of_monic_factor D.denDist hQ qd,
      fun h ↦ D.numZero (ep ▸ zn P h),fun h ↦ D.denZero (eq ▸ zn Q h),ep,eq⟩⟩


def fourierUnit (p : ℕ) [Fact p.Prime] {N : ℕ} (x : IntegralFourier.jField N) (nx : x.val ≠ 0) :
    (Weierstrass.Frac p)ˣ :=
  Units.mk0 (IntegralFourier.specialize ℤ_[p] x.val) ((IntegralFourier.specialize ℤ_[p]).injective.ne nx |>.trans_eq (map_zero _))

theorem divisor_of_reduced_root (z : (Weierstrass.Frac p)ˣ) (β : ℂ_[p]) (nz : β ≠ 0) (disc : ‖β‖ < 1)
    (root : (((fractionReduction z).num * (fractionReduction z).den).map (coeffMap p ℂ_[p])).IsRoot β) :
    DiscCenter.germValuation β (fracGerm p ℂ_[p] β disc z.val) ≠ 1 := by
  intro trivial
  let D := fractionReduction z
  let e := coeffMap p ℂ_[p]
  have eqn := fraction_order z β nz disc
  change -log _ = ((D.num.map e).rootMultiplicity β : ℤ) - (D.den.map e).rootMultiplicity β at eqn
  rw [trivial,WithZero.log_one,neg_zero] at eqn
  have hr : (D.num.map e).IsRoot β ∨ (D.den.map e).IsRoot β := by
    simpa only [Polynomial.IsRoot,Polynomial.map_mul,eval_mul,mul_eq_zero] using root
  have cp := completed_disjoint D β
  rcases hr with h | h
  · have hn : 0 < (D.num.map e).rootMultiplicity β := rootMultiplicity_pos'.mpr ⟨(D.numDist.monic.map _).ne_zero,h⟩
    have hz := rootMultiplicity_eq_zero (show ¬ (D.den.map e).IsRoot β from fun hh ↦ cp ⟨h,hh⟩)
    omega
  · have hn : 0 < (D.den.map e).rootMultiplicity β := rootMultiplicity_pos'.mpr ⟨(D.denDist.monic.map _).ne_zero,h⟩
    have hz := rootMultiplicity_eq_zero (show ¬ (D.num.map e).IsRoot β from fun hh ↦ cp ⟨hh,h⟩)
    omega

/-- An actual rational modular Fourier function, an arbitrary finite set of
bad primes and an initial complex clearing polynomial determine one integral
polynomial clearing *both* reduced local factors at every listed prime. -/
theorem common_reduced_denominator {N : ℕ} (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    {ι : Type*} [Fintype ι] (prime : ι → ℕ) [∀ i, Fact (prime i).Prime] (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∀ i,
      let D := fractionReduction (fourierUnit (prime i) x nx)
      ((D.num * D.den : ℤ_[prime i][X]) : Weierstrass.Series (prime i)) ∣
        PowerSeries.map (Int.castRingHom ℤ_[prime i]) (clearedJSeries P) := by
  let D (i : ι) := fractionReduction (fourierUnit (prime i) x nx)
  apply common_denominator_of_fourier_divisor N x nx prime (fun i ↦ (D i).num * (D i).den)
    (fun i ↦ (D i).numDist.mul (D i).denDist) _ _ A an
  · intro i
    simpa [Polynomial.coeff_zero_eq_eval_zero,eval_mul] using mul_ne_zero (D i).numZero (D i).denZero
  · intro i β hb nz root
    exact divisor_of_reduced_root (fourierUnit (prime i) x nx) β nz hb root

end OggCES.J0.PadicDisc
