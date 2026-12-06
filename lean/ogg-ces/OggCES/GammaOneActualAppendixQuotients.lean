import OggCES.GammaOneAppendixProjectionBridge
import OggCES.GammaOneAppendixCharacters

/-! # The quotients of the actual rational cuspidal groups at levels 25, 49 and 121 -/

noncomputable section
namespace OggCES.J1.Cuspidal

open OggCES.J1.Yang

namespace At25

private abbrev labels := squareCuspLabel (p:=5) (by decide) (by decide)
private abbrev orders := labeledYangOrders (N:=25) (by decide) labels

/-- The geometric projected Yang principal lattice at level 25. -/
theorem orders_range : orders.range = Level25.lattice := by
  ext v
  rw [Level25.mem_lattice]
  change v ∈ (labeledYangOrders (N:=5^2) (by decide) (squareCuspLabel (p:=5) (by decide) (by decide))).range ↔
    Level25.InProjection ⟨v 0,v 1,v 2⟩
  rw [mem_squareYangOrders]
  constructor
  · rintro ⟨m,admiss,h⟩
    exact ⟨m,admiss,h 0,h 1,h 2⟩
  · rintro ⟨m,admiss,h0,h1,h2⟩
    refine ⟨m,admiss,fun i ↦ ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private def projected : rationalCuspidalQuotient 25 ≃+ ((Fin 3 → ℤ) ⧸ Level25.lattice) :=
  (labeledYangQuotientEquiv (N:=25) (by decide) (by decide) (by decide) labels
    (squareCuspLabel_bijective (p:=5) (by decide) (by decide))).trans
      (QuotientAddGroup.quotientAddEquivOfEq orders_range)

/-- Every rational cuspidal class on X₁(25) is a sum of differences of rational cusps. -/
theorem rationalCuspidal_eq_differences : rationalCuspidalClasses 25 = rationalCuspDifferences 25 := by
  have trivial : Subsingleton (rationalCuspidalQuotient 25) :=
    ⟨fun x y ↦ projected.injective (@Subsingleton.elim _ Level25.quotient_subsingleton _ _)⟩
  apply le_antisymm _ (differences_le_rational 25)
  intro x hx
  let D : rationalCuspidalClasses 25 := ⟨x,hx⟩
  exact (QuotientAddGroup.eq_zero_iff (N := (rationalCuspDifferences 25).comap (rationalCuspidalClasses 25).subtype) D).mp
    (trivial.elim _ _)

end At25

namespace At49

private abbrev labels := squareCuspLabel (p:=7) (by decide) (by decide)
private abbrev orders := labeledYangOrders (N:=49) (by decide) labels

/-- The geometric projected Yang principal lattice at level 49. -/
theorem orders_range : orders.range = Level49.lattice := by
  ext v
  rw [Level49.mem_lattice]
  change v ∈ (labeledYangOrders (N:=7^2) (by decide) (squareCuspLabel (p:=7) (by decide) (by decide))).range ↔
    Level49.InProjection ⟨v 0,v 1,v 2,v 3⟩
  rw [mem_squareYangOrders]
  constructor
  · rintro ⟨m,admiss,h⟩
    exact ⟨m,admiss,h 0,h 1,h 2,h 3⟩
  · rintro ⟨m,admiss,h0,h1,h2,h3⟩
    refine ⟨m,admiss,fun i ↦ ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private def projected : rationalCuspidalQuotient 49 ≃+ ((Fin 4 → ℤ) ⧸ Level49.lattice) :=
  (labeledYangQuotientEquiv (N:=49) (by decide) (by decide) (by decide) labels
    (squareCuspLabel_bijective (p:=7) (by decide) (by decide))).trans
      (QuotientAddGroup.quotientAddEquivOfEq orders_range)

/-- The actual cuspidal quotient at level 49 is cyclic of order 2. -/
def cuspidalQuotientEquiv : rationalCuspidalQuotient 49 ≃+ ZMod 2 :=
  projected.trans Level49.quotientEquiv

end At49

namespace At121

private abbrev labels := squareCuspLabel (p:=11) (by decide) (by decide)
private abbrev orders := labeledYangOrders (N:=121) (by decide) labels

set_option maxHeartbeats 1200000 in
/-- The geometric projected Yang principal lattice at level 121. -/
theorem orders_range : orders.range = Level121.lattice := by
  ext v
  rw [Level121.mem_lattice]
  change v ∈ (labeledYangOrders (N:=11^2) (by decide) (squareCuspLabel (p:=11) (by decide) (by decide))).range ↔
    Level121.InProjection ⟨v 0,v 1,v 2,v 3,v 4,v 5⟩
  rw [mem_squareYangOrders]
  constructor
  · rintro ⟨m,admiss,h⟩
    exact ⟨m,admiss,h 0,h 1,h 2,h 3,h 4,h 5⟩
  · rintro ⟨m,admiss,h0,h1,h2,h3,h4,h5⟩
    refine ⟨m,admiss,fun i ↦ ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

private def projected : rationalCuspidalQuotient 121 ≃+ ((Fin 6 → ℤ) ⧸ Level121.lattice) :=
  (labeledYangQuotientEquiv (N:=121) (by decide) (by decide) (by decide) labels
    (squareCuspLabel_bijective (p:=11) (by decide) (by decide))).trans
      (QuotientAddGroup.quotientAddEquivOfEq orders_range)

/-- The actual cuspidal quotient at level 121 is cyclic of order 25. -/
def cuspidalQuotientEquiv : rationalCuspidalQuotient 121 ≃+ ZMod 25 :=
  projected.trans Level121.quotientEquiv

end At121

end OggCES.J1.Cuspidal

