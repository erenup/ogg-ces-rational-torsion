import OggCES.GammaOnePrimeCuspClassification

/-! # Degrees of Galois-invariant cusp divisors at prime level -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation

variable (p : ℕ) [Fact p.Prime]
local notation "G" => arithmeticGalois (x1FunctionField p)
local notation "E" => x1FunctionFieldBar p
local notation "C" => AlgebraicClosure ℚ

/-- A divisor fixed by the absolute Galois group has the same coefficient at
every point in the orbit of the Fricke cusp. -/
theorem prime_cyclotomic_coefficient (D : Divisor C E)
    (fixed : ∀ σ : GaloisGroup, G σ • D = D) (d : (ZMod p)ˣ) :
    D (primeCyclotomicCusp p d) = D (primeFrickeCusp p) := by
  obtain ⟨τ,hτ⟩ := primeCyclotomicCusp_reached p d
  simpa only [hτ,fixed] using SemilinearAut.divisor_smul_apply_smul
    (G τ) D (primeFrickeCusp p)

/-- Summing a cuspidal divisor over the complete list of distinct degree-one places. -/
theorem prime_cusp_degree (large : 5 ≤ p) (D : Divisor C E)
    (atOpen : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → D v = 0) :
    D.degree = (∑ i : ↥(indices p), D (primeRationalCusp p i)) +
      ∑ i : ↥(indices p), D (primeCyclotomicCusp p (primeLabelUnit p i)⁻¹) := by
  classical
  let I := ↥(indices p) ⊕ ↥(indices p)
  let lab (i : I) : GeometricPlace p := (primeCuspOfLabel p i).val
  have inj : Function.Injective lab := fun i k h ↦ primeCuspOfLabel_injective p large (Subtype.ext h)
  have expand : D = ∑ i : I, Finsupp.single (lab i) (D (lab i)) := by
    ext v
    rw [Finsupp.finsetSum_apply]
    by_cases hv : v.ord (geometricJ p) < 0
    · obtain ⟨i,hi⟩ := (primeCuspOfLabel_bijective p large).2 ⟨v,hv⟩
      have e : lab i = v := congrArg Subtype.val hi
      rw [← e]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ ne ↦ by
        rw [Finsupp.single_apply,if_neg (fun h ↦ ne (inj h))]),Finsupp.single_eq_same]
    · have off (i : I) : lab i ≠ v := fun e ↦ hv (e ▸ (primeCuspOfLabel p i).property)
      simp [off,atOpen v (le_of_not_gt hv)]
  have degree := congrArg (Divisor.degree (K := C) (F := ↥E)) expand
  rw [map_sum] at degree
  simp only [Divisor.degree_single,geometric_place_degree,Nat.cast_one,mul_one] at degree
  exact degree.trans (Fintype.sum_sum_type _)

/-- In the invariant case the entire second orbit contributes its cardinality
times the coefficient at a single Fricke cusp. -/
theorem prime_invariant_degree (large : 5 ≤ p) (D : Divisor C E)
    (atOpen : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → D v = 0)
    (fixed : ∀ σ : GaloisGroup, G σ • D = D) :
    D.degree = (∑ i : ↥(indices p), D (primeRationalCusp p i)) +
      (((p-1)/2:ℕ):ℤ)*D (primeFrickeCusp p) := by
  have count : (Finset.univ : Finset ↥(indices p)).card = (p-1)/2 := by
    change (indices p).attach.card = _
    rw [Finset.card_attach,indices,Nat.card_Icc,Nat.add_sub_cancel]
  rw [prime_cusp_degree p large D atOpen]
  simp only [prime_cyclotomic_coefficient p D fixed,Finset.sum_const,count,nsmul_eq_mul]

/-- Rationality of a geometric cusp is equivalent to membership in the width-one
diamond orbit. The complementary orbit has at least two distinct members. -/
theorem prime_cusp_fixed_iff (large : 5 ≤ p) (v : GeometricPlace p) (hv : v.ord (geometricJ p) < 0) :
    (∀ σ : GaloisGroup, G σ • v = v) ↔ inInfinityOrbit p v := by
  constructor
  · intro fixed
    by_contra outside
    obtain ⟨s,hs⟩ := prime_cusp_complement_reached p large v hv outside
    have all (d : (ZMod p)ˣ) : primeCyclotomicCusp p d = v := by
      obtain ⟨t,ht⟩ := primeCyclotomicCusp_reached p d
      have move := fixed (t*s⁻¹)
      rw [map_mul,map_inv,← hs,mul_smul,inv_smul_smul,ht] at move
      exact move.trans hs
    let i : ↥(indices p) := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    let k : ↥(indices p) := ⟨2,Finset.mem_Icc.mpr ⟨by decide,by omega⟩⟩
    have same : primeCuspOfLabel p (.inr i) = primeCuspOfLabel p (.inr k) :=
      Subtype.ext ((all _).trans (all _).symm)
    have e := Sum.inr.inj (primeCuspOfLabel_injective p large same)
    exact (by decide : (1:ℕ) ≠ 2) (congrArg Subtype.val e)
  · rintro ⟨d,rfl⟩
    exact (Diamond.rational_cusp_image p d _ (infinity_pole p) (infinity_fixed p)).2

end OggCES.J1.Cuspidal

