import OggCES.GammaZeroSignedCuspidalThreeOrder
import OggCES.GammaZeroSquarefreeCuspidalDivision
import OggCES.GammaZeroOpenFactorization
import OggCES.PrimeLevelTorsionAssembly
import GoodFibreWeilBound
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Exact cuspidal cardinalities and the squarefree rational torsion bound -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open ModularCurve UpstreamModular
variable (N : ℕ) [NeZero N]

omit [NeZero N] in
private theorem signed_product_ne_zero (e : ℕ → Bool) :
    (∏ p ∈ N.primeFactors, (1+primeSign e p*(p:ℤ)))≠0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have lo : (2:ℤ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  cases h : e p <;> simp [primeSign,h] <;> omega

/-- The three-part of the signed cuspidal order, with the all-positive
system contributing the trivial group. -/
def signedThreeCard (e : ℕ → Bool) : ℕ := by
  classical
  exact if ∀ p ∈ N.primeFactors, e p=true then 1 else
    3^(padicValInt 3 (∏ p ∈ N.primeFactors, (1+primeSign e p*(p:ℤ))) - 1)

/-- The squarefree cuspidal sign component has cardinality
3^max(v₃(∏(1+εₚp))−1,0) for nontrivial signs, and one for the trivial signs. -/
theorem signed_cuspidal_three_cardinality (level : Squarefree N) (e : ℕ → Bool) :
    Nat.card (rationalCuspidalPoints N ⊓ signedThree N (fun p => e p.val) : AddSubgroup _) = signedThreeCard N e := by
  classical
  let P := signedThree N (fun p => e p.val)
  let H := rationalCuspidalPoints N ⊓ P
  change Nat.card H=_
  by_cases plus : ∀ p∈N.primeFactors, e p=true
  · rw [signedThreeCard,if_pos plus]
    have sub : Subsingleton H := ⟨fun x y => by
      have trivial (x : H) : x.val=0 := by
        obtain ⟨k,kill⟩ := x.property.2.2
        apply fixed_cuspidal_odd_eq_zero N level x.val x.property.1 ((show Odd (3:ℕ) by decide).pow (n:=k)) kill
        intro p
        have sign := x.property.2.1 p
        have es := plus p.val (Finset.mem_filter.mp p.property).1
        simpa only [OggCES.signHom,es,if_true,AddMonoidHom.id_apply] using sign
      exact Subtype.ext ((trivial x).trans (trivial y).symm)⟩
    exact Nat.card_unique
  · have negative : ∃ p ∈ N.primeFactors, e p=false := by
      simpa only [not_forall,exists_prop,Bool.not_eq_true] using plus
    rw [signedThreeCard,if_neg plus]
    let U := ∏ p ∈ N.primeFactors, (1+primeSign e p*(p:ℤ))
    let v := padicValInt 3 U
    have nonzero : U≠0 := signed_product_ne_zero N e
    have cyclic : IsAddCyclic H := by
      change IsAddCyclic (rationalCuspidalPoints N ⊓ (OggCES.jointSignSubgroup _ _ ⊓ _) : AddSubgroup _)
      rw [← inf_assoc]
      exact signed_primary_cuspidal_cyclic N level _ 3 (by decide)
    obtain ⟨g,spans⟩ := cyclic.exists_generator
    have gc : addOrderOf g.val=Nat.card H := (AddSubgroup.addOrderOf_coe g).trans (addOrderOf_eq_card_of_forall_mem_zmultiples spans)
    obtain ⟨j,kill⟩ := g.property.2.2
    obtain ⟨b,_,gb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (addOrderOf_dvd_of_nsmul_eq_zero kill)
    have card := gc.symm.trans gb
    rw [card]
    change (3:ℕ)^b=3^(v-1)
    apply congrArg ((3:ℕ)^·)
    apply le_antisymm
    · cases b with
      | zero => exact Nat.zero_le _
      | succ k =>
        have d := (signed_cuspidal_three_order_iff N level e negative k).mp ⟨g.val,g.property.1,g.property.2.1,gb⟩
        have le : k+2≤v := ((padicValInt_dvd_iff (p:=3) (k+2) U).mp d).resolve_left nonzero
        omega
    · cases hv : v-1 with
      | zero => exact Nat.zero_le _
      | succ k =>
        have d : (3:ℤ)^(k+2) ∣ U := (padicValInt_dvd_iff (p:=3) (k+2) U).mpr (Or.inr (by change k+2≤v; omega))
        obtain ⟨x,cv,sg,ord⟩ := (signed_cuspidal_three_order_iff N level e negative k).mpr d
        have primary : x∈AddCommGroup.primaryComponent (rationalJZero N) 3 := ⟨k+1,ord ▸ addOrderOf_nsmul_eq_zero x⟩
        let y : H := ⟨x,cv,sg,primary⟩
        have dv : 3^(k+1) ∣ (3:ℕ)^b := by
          rw [← card,← ord,AddSubgroup.addOrderOf_coe y]
          exact addOrderOf_dvd_natCard y
        exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<3)).mp (Nat.le_of_dvd (by positivity) dv)

private theorem signed_three_finite (e : exactPrimes N → Bool) : Finite (signedThree N e) := by
  obtain ⟨q,big,prime⟩ := Nat.exists_infinite_primes (N+1)
  let : Fact q.Prime := ⟨prime⟩
  have good : ¬q∣N := fun d => (Nat.not_succ_le_self N) (big.trans (Nat.le_of_dvd (NeZero.pos N) d))
  let P := AddCommGroup.primaryComponent (rationalJZero N) 3
  let _ : Finite P := (Cuspidal.rational_primary_card_le_weil N q good 3 Nat.prime_three (by decide)).1
  exact Finite.of_injective (AddSubgroup.inclusion (show signedThree N e ≤ P from inf_le_right)) (AddSubgroup.inclusion_injective _)

/-- The squarefree three-primary Ogg assertion is equivalent to the explicit
numerical inequalities for the rational sign groups. -/
theorem squarefree_three_primary_iff_cardinality_bounds (level : Squarefree N) :
    AddCommGroup.primaryComponent (rationalJZero N) 3 ≤ rationalCuspidalPoints N ↔
      ∀ e : ℕ → Bool, Nat.card (signedThree N (fun p => e p.val)) ≤ signedThreeCard N e := by
  classical
  rw [three_primary_le_iff_each_sign]
  constructor
  · intro full e
    have eqn := inf_eq_right.mpr (full (fun p => e p.val))
    rw [← signed_cuspidal_three_cardinality N level e,eqn]
  · intro bounds s
    let e (p : ℕ) := if h : p∈exactPrimes N then s ⟨p,h⟩ else true
    have agree : (fun p : exactPrimes N => e p.val)=s := funext fun p => dif_pos p.property
    have b := bounds e
    rw [← signed_cuspidal_three_cardinality N level e,agree] at b
    let _ : Finite (signedThree N s) := signed_three_finite N s
    exact inf_eq_right.mp (AddSubgroup.eq_of_le_of_card_ge inf_le_right b)

/-- At squarefree level the explicit signed rational bounds are the remaining
condition for the full pair of equalities in Theorem A. -/
theorem squarefree_theoremA_iff_cardinality_bounds (level : Squarefree N) :
    (AddCommGroup.torsion (rationalJZero N)=geometricCuspidalPoints N ∧
      geometricCuspidalPoints N=rationalCuspidalPoints N) ↔
      ∀ e : ℕ → Bool, Nat.card (signedThree N (fun p => e p.val)) ≤ signedThreeCard N e := by
  rw [← squarefree_three_primary_iff_cardinality_bounds N level]
  constructor
  · rintro ⟨geometric,rational⟩ x ⟨k,kills⟩
    rw [← rational,← geometric]
    exact (AddCommGroup.mem_torsion x).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3^k,by positivity,kills⟩)
  · intro three
    exact theoremA_of_two_three_factorizations N (open_factorization_away_three (by decide : 2≠3) N)
      ((open_factorization_iff_primary Nat.prime_three).mpr three)

end OggCES.J0.AtkinLehnerSigns

