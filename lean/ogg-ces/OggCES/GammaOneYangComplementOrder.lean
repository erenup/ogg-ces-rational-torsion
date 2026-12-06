import OggCES.GammaOnePrimeDivisorDegree
import OggCES.GammaOneYangModularUnits
import Mathlib.Algebra.BigOperators.Intervals

/-! # Orders of the powered Yang factors on the complementary prime-level cusp orbit -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal

private theorem sum_bernoulli_initial (N k : ℕ) :
    ∑ a ∈ Finset.Icc 1 k, bernoulliNumerator N a =
      (k:ℤ)*(((k:ℤ)+1)*(2*k+1)-3*((k:ℤ)+1)*N+(N:ℤ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k+1),ih]
    unfold bernoulliNumerator
    push_cast
    ring

/-- The sum of the orders of E₁^(12p) at the rational cusps. -/
theorem sum_bernoulli_labels {p : ℕ} (odd : Odd p) :
    (∑ a : ↥(indices p), bernoulliNumerator p a.val) = -(p:ℤ)*(((p-1)/2:ℕ):ℤ) := by
  rw [Finset.sum_coe_sort,indices,sum_bernoulli_initial]
  obtain ⟨k,hk⟩ := odd
  have half : (p-1)/2 = k := by omega
  rw [half,hk]
  push_cast
  ring

variable {p : ℕ} [Fact p.Prime]
local notation "F" => x1FunctionField p
local notation "ι" => rationalFunctionHom F

/-- Every rational function has constant order on the cyclotomic orbit. -/
theorem rational_cyclotomic_order {f : F} (nf : f ≠ 0) (d : (ZMod p)ˣ) :
    (primeCyclotomicCusp p d).ord (ι f) = (primeFrickeCusp p).ord (ι f) := by
  obtain ⟨D,_,fixed,ord⟩ := exists_invariant_principal p nf
  simpa only [ord] using prime_cyclotomic_coefficient p D.val fixed d

/-- The first powered Yang unit has order p at the Fricke cusp. Its orders at
the rational cusps already account for the entire opposite degree. -/
theorem first_yang_fricke_order (large : 5 ≤ p) (odd : Odd p) (one : 1 ∈ indices p) :
    (primeFrickeCusp p).ord (ι (rationalFunction p odd (singlePower p 1) (singlePower_lattice one)).val) = p := by
  let f := rationalFunction p odd (singlePower p 1) (singlePower_lattice one)
  obtain ⟨D,_,fixed,ord⟩ := exists_invariant_principal p f.ne_zero
  have openZero (v : GeometricPlace p) (hv : 0 ≤ v.ord (geometricJ p)) : D.val v = 0 :=
    (ord v).trans (rationalFunction_open_unit p odd _ _ v hv)
  have values (a : ↥(indices p)) : D.val (primeRationalCusp p a) = bernoulliNumerator p a.val := by
    rw [ord]
    let d := primeLabelUnit p a
    have hd : d.val.val = a.val := primeLabelUnit_index p a
    exact (rational_diamond_yang_order odd one d (hd.symm ▸ a.property)).trans (congrArg (bernoulliNumerator p) hd)
  have degree := prime_invariant_degree p large D.val openZero fixed
  rw [show D.val.degree = 0 from D.property] at degree
  simp only [values,sum_bernoulli_labels odd,ord] at degree
  let k : ℤ := (((p-1)/2 : ℕ):ℤ)
  have nk : k ≠ 0 := by dsimp [k]; omega
  change (primeFrickeCusp p).ord (ι f.val) = p
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show k*((primeFrickeCusp p).ord (ι f.val) - (p:ℤ)) = 0 from by
    dsimp only [k]
    linear_combination -degree)).resolve_left nk

/-- Each powered factor E_a^(12p) has order p at every place in the
complementary orbit, for every prime p≥5. -/
theorem single_yang_cyclotomic_order (large : 5 ≤ p) (odd : Odd p) (g : ℕ) (hg : g ∈ indices p)
    (d : (ZMod p)ˣ) :
    (primeCyclotomicCusp p d).ord (ι (rationalFunction p odd (singlePower p g) (singlePower_lattice hg)).val) = p := by
  have one : 1 ∈ indices p := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  let a : ↥(indices p) := ⟨g,hg⟩
  let u := primeLabelUnit p a
  have idx : u.val.val = g := primeLabelUnit_index p a
  have h := pullback_single_yang odd one u (idx.symm ▸ hg)
  simp only [idx] at h
  rw [rational_cyclotomic_order (rationalFunction p odd _ _).ne_zero,← h,Diamond.order_pullback,
    ← primeCyclotomicCusp_diamond,rational_cyclotomic_order (rationalFunction p odd _ _).ne_zero,
    first_yang_fricke_order large odd one]

end OggCES.J1.Yang

