import OggCES.TheoremAThreePower
import OggCES.GenusOnePrimeTorsion
import OggCES.OpenFactorizationFromPrimary

/-! # Integral assembly on the actual J₀ and small prime-level base cases -/

noncomputable section
namespace OggCES.J0.UpstreamModular
open ModularCurve

private theorem primary_is_torsion {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime) :
    AddCommGroup.primaryComponent G p ≤ AddCommGroup.torsion G := by
  rintro x ⟨k,hk⟩
  exact (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p^k,pow_pos hp.pos _,hk⟩)

/-- The unrestricted large-prime theorem leaves just the dyadic and ternary
open-divisor factorizations to obtain all three entire subgroup equalities. -/
theorem theoremA_of_two_three_factorizations (N : ℕ) [NeZero N]
    (two : OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) 2)
    (three : OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) 3) :
    AddCommGroup.torsion (rationalJZero N) = geometricCuspidalPoints N ∧
      geometricCuspidalPoints N = rationalCuspidalPoints N := by
  obtain ⟨rg,gt⟩ := rational_cuspidal_inclusions N
  have all : AddCommGroup.torsion (rationalJZero N) ≤ rationalCuspidalPoints N := by
    apply OggCES.torsion_le_of_primary_le
    intro p hp
    by_cases h2 : p=2
    · subst p; exact (open_factorization_iff_primary hp).mp two
    by_cases h3 : p=3
    · subst p; exact (open_factorization_iff_primary hp).mp three
    have bound := hp.two_le
    have h4 : p≠4 := fun e ↦ (by decide : ¬Nat.Prime 4) (e ▸ hp)
    let : Fact p.Prime := ⟨hp⟩
    intro x hx
    have mem : x ∈ AddCommGroup.torsion (rationalJZero N) ⊓ AddCommGroup.primaryComponent _ p :=
      ⟨primary_is_torsion hp hx,hx⟩
    obtain ⟨hg,hr⟩ := three_primary (ℓ:=p) (by omega) N
    rw [hg,hr] at mem
    exact mem.1
  exact ⟨le_antisymm (all.trans rg) gt,le_antisymm (gt.trans all) rg⟩

/-- A known torsion order prime to p gives the open-divisor factorization
at p without a comparison of the different descriptions of rational cusps. -/
theorem factorization_of_coprime_torsion_card {N p : ℕ} [NeZero N] (hp : p.Prime)
    (cop : (Nat.card (AddCommGroup.torsion (rationalJZero N))).Coprime p) :
    OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) p := by
  apply (open_factorization_iff_primary hp).mpr
  intro x hx
  let y : AddCommGroup.torsion (rationalJZero N) := ⟨x,primary_is_torsion hp hx⟩
  obtain ⟨k,hk⟩ := hx
  have kill : p^k • y = 0 := Subtype.ext hk
  have d := Nat.dvd_gcd (addOrderOf_dvd_natCard y) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
  rw [(cop.pow_right k).gcd_eq_one] at d
  have z := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one d)
  have ex : x=0 := congrArg Subtype.val z
  exact ex ▸ (rationalCuspidalPoints N).zero_mem

/-- The actual rational torsion orders five and four provide the prime-to-order
base cases at eleven and seventeen for norm descent through their powers. -/
theorem factorization_at_eleven_or_seventeen {N p : ℕ} [NeZero N] (hp : p.Prime)
    (level : N=11 ∨ N=17) (cop : (if N=11 then 5 else 4).Coprime p) :
    OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) p := by
  have card := (Cuspidal.theoremA_at_eleven_or_seventeen N level).2.2
  apply factorization_of_coprime_torsion_card hp
  change (Nat.card (AddCommGroup.torsion (Cuspidal.rationalPoints N))).Coprime p
  rwa [card]

end OggCES.J0.UpstreamModular

