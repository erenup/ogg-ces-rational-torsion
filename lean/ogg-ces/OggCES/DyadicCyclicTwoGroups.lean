import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # Abelian two-subgroups with a unique involution are cyclic -/

noncomputable section
namespace OggCES.J0.DyadicCohomology

/-- Successive squaring has fibers of size at most two. Applied to an
element of maximal order this gives a generator. -/
theorem cyclic_of_unique_involution {G : Type*} [CommGroup G] [Finite G]
    (two : IsPGroup 2 G) (uniq : ∀ x y : G, x^2=1 → y^2=1 → x≠1 → y≠1 → x=y) : IsCyclic G := by
  classical
  let K (n : ℕ) : Subgroup G := (powMonoidHom (α:=G) (2^n)).ker
  have bound (n : ℕ) : Nat.card (K n) ≤ 2^n := by
    induction n with
    | zero =>
      have bot : K 0=⊥ := by ext x; simp [K,MonoidHom.mem_ker]
      simp [bot]
    | succ n ih =>
      let f : K (n+1) →* K n := {
        toFun := fun x ↦ ⟨x.val^2, by
          change (x.val^2)^(2^n)=1
          simpa only [← pow_mul,Nat.pow_succ'] using (show x.val^(2^(n+1))=1 from x.property)⟩
        map_one' := Subtype.ext (one_pow 2)
        map_mul' := fun x y ↦ Subtype.ext (mul_pow x.val y.val 2) }
      have small : Nat.card f.ker ≤ 2 := by
        let j (x : f.ker) : Bool := decide (x.val.val=1)
        have inj : Function.Injective j := by
          intro x y eqn
          have sx : x.val.val^2=1 := congrArg Subtype.val x.property
          have sy : y.val.val^2=1 := congrArg Subtype.val y.property
          have eqone : x.val.val=1 ↔ y.val.val=1 := by simpa [j] using eqn
          apply Subtype.ext
          apply Subtype.ext
          by_cases h : x.val.val=1
          · exact h.trans (eqone.mp h).symm
          · exact uniq _ _ sx sy h (mt eqone.mpr h)
        simpa using Nat.card_le_card_of_injective j inj
      calc
        Nat.card (K (n+1)) = Nat.card f.ker * Nat.card f.range := by rw [← f.ker.card_mul_index,Subgroup.index_ker]
        _ ≤ 2 * 2^n := Nat.mul_le_mul small ((Nat.card_le_card_of_injective _ f.range.subtype_injective).trans ih)
        _ = _ := Nat.pow_succ'.symm
  obtain ⟨x,hx⟩ := Monoid.exists_orderOf_eq_exponent (G:=G) Monoid.ExponentExists.of_finite
  obtain ⟨n,hn⟩ := two x
  have dvd := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  have top : K k=⊤ := by
    apply top_unique
    intro a _
    change a^(2^k)=1
    rw [← hk,hx,Monoid.pow_exponent_eq_one]
  have size := bound k
  rw [top] at size
  change Nat.card (Set.univ : Set G) ≤ 2^k at size
  rw [Nat.card_congr (Equiv.Set.univ G)] at size
  exact isCyclic_of_card_le_orderOf x (hk ▸ size)

end OggCES.J0.DyadicCohomology

