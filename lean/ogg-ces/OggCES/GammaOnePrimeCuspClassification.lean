import OggCES.GammaOneRationalDiamondCusps
import OggCES.GammaOneFrickeOrbit
import OggCES.GammaOneHeckeCuspOrbits

/-! # All geometric cusps of X₁(p) and the Hecke action on rational cusp divisors -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation

variable (p : ℕ) [Fact p.Prime]
local notation "G" => arithmeticGalois (x1FunctionField p)

/-- The two kinds of prime-level cusps, each indexed by 1 through (p−1)/2. -/
def primeCuspOfLabel : ↥(indices p) ⊕ ↥(indices p) →
    {v : GeometricPlace p // v.ord (geometricJ p) < 0}
  | .inl a => ⟨primeRationalCusp p a,(primeRationalCusp_order p a).trans_lt (by decide)⟩
  | .inr a => ⟨primeCyclotomicCusp p (primeLabelUnit p a)⁻¹,by
      rw [primeCyclotomicCusp_order]
      exact neg_neg_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)⟩

theorem primeCuspOfLabel_injective (large : 5 ≤ p) : Function.Injective (primeCuspOfLabel p) := by
  have disjoint (a b : ↥(indices p)) :
      primeRationalCusp p a ≠ primeCyclotomicCusp p (primeLabelUnit p b)⁻¹ := by
    intro h
    have eqn := congrArg (fun v : GeometricPlace p ↦ v.ord (geometricJ p)) h
    change (primeRationalCusp p a).ord _ = (primeCyclotomicCusp p _).ord _ at eqn
    rw [primeRationalCusp_order,primeCyclotomicCusp_order] at eqn
    omega
  rintro (a|a) (b|b) eqn
  · exact congrArg Sum.inl (primeRationalCusp_injective p large (congrArg Subtype.val eqn))
  · exact (disjoint a b (congrArg Subtype.val eqn)).elim
  · exact (disjoint b a (congrArg Subtype.val eqn.symm)).elim
  · have h := congrArg Subtype.val eqn
    let w := SemilinearAut.ofAlgAut (primeFricke p)
    change w⁻¹ • primeRationalCusp p a = w⁻¹ • primeRationalCusp p b at h
    exact congrArg Sum.inr (primeRationalCusp_injective p large (MulAction.injective w⁻¹ h))

/-- The explicit two families exhaust every geometric place where j has a pole. -/
theorem primeCuspOfLabel_bijective (large : 5 ≤ p) : Function.Bijective (primeCuspOfLabel p) := by
  let P := {v : GeometricPlace p // v.ord (geometricJ p) < 0}
  have card : Nat.card P = p-1 := prime_geometric_cusp_count p large
  have pos : 0 < Nat.card P := by omega
  let : Finite P := (Nat.card_pos_iff.mp pos).2
  have labels : Nat.card ↥(indices p) = (p-1)/2 := by
    rw [Nat.card_eq_finsetCard,indices,Nat.card_Icc,Nat.add_sub_cancel]
  apply (Nat.bijective_iff_injective_and_card (primeCuspOfLabel p)).mpr
  refine ⟨primeCuspOfLabel_injective p large,?_⟩
  rw [Nat.card_sum,labels,card]
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  omega

/-- Each geometric cusp outside the rational diamond orbit is a Galois
conjugate of the Fricke cusp. -/
theorem prime_cusp_complement_reached (large : 5 ≤ p) (v : GeometricPlace p)
    (pole : v.ord (geometricJ p) < 0) (outside : ¬ inInfinityOrbit p v) :
    ∃ τ : GaloisGroup, G τ • primeFrickeCusp p = v := by
  obtain ⟨a,ha⟩ := (primeCuspOfLabel_bijective p large).2 ⟨v,pole⟩
  cases a with
  | inl i => exact (outside ⟨_,(congrArg Subtype.val ha).symm⟩).elim
  | inr i =>
    obtain ⟨τ,h⟩ := primeCyclotomicCusp_reached p (primeLabelUnit p i)⁻¹
    exact ⟨τ,h.trans (congrArg Subtype.val ha)⟩

theorem prime_cusp_complement_transitive (large : 5 ≤ p) (v w : GeometricPlace p)
    (hv : v.ord (geometricJ p) < 0) (hw : w.ord (geometricJ p) < 0)
    (outV : ¬ inInfinityOrbit p v) (outW : ¬ inInfinityOrbit p w) :
    ∃ τ : GaloisGroup, G τ • v = w := by
  obtain ⟨s,hs⟩ := prime_cusp_complement_reached p large v hv outV
  obtain ⟨t,ht⟩ := prime_cusp_complement_reached p large w hw outW
  exact ⟨t*s⁻¹,by rw [map_mul,map_inv,← hs,mul_smul,inv_smul_smul,ht]⟩

/-- Manuscript Lemma hecke1(b) on every prime-level X₁(p). -/
theorem theta_prime_invariant_cusp (large : 5 ≤ p) {r : ℕ} [Fact r.Prime] (good : r.Coprime p)
    (D : Divisor (AlgebraicClosure ℚ) (x1FunctionFieldBar p))
    (atOpen : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → D v = 0)
    (fixed : ∀ τ : GaloisGroup, G τ • D = D) :
    theta good D = 0 :=
  theta_zero_of_transitive_complement good (prime_cusp_complement_transitive p large) D atOpen fixed

end OggCES.J1.Cuspidal

