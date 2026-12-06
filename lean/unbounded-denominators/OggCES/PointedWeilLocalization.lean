module

public import OggCES.CompactLocalization
public import OggCES.InfinityOffAffine

/-! Degree-zero lifts of actual open divisors, using the rational point at
infinity and the boundary localization sequence. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NormalizedCharts GlobalTate IsDedekindDomain

open scoped Polynomial RatFunc
attribute [local instance] GlobalTate.ratAlg GlobalTate.polyAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)

local notation "C" => model k N hn
local notation "R" => affineRing k N hn
local notation "deg" => degree (modelToConstants k N hn)

def degreeZero := (deg).ker

theorem restrict_infinity (z : ℤ) : restrict k N hn (sectionDegree k N hn z) = 0 := by
  ext v
  change Finsupp.single (infinity k N hn) z (finitePoint k N hn v) = 0
  apply Finsupp.single_eq_of_ne
  intro h
  exact infinity_outside k N hn ((in_finite_chart_iff k N hn _).mp ⟨v,h⟩)

/-- The actual divisor on the compact curve that extends the given finite
divisor and has degree zero. Its only extra coefficient is at infinity. -/
def extendDegreeZero : AffinePicard.Div R →+ degreeZero k N hn where
  toFun d :=
    let b := Finsupp.embDomain (finitePoint k N hn) d
    ⟨b - sectionDegree k N hn (deg b),by
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub,degree_section,sub_self]⟩
  map_zero' := by apply Subtype.ext; change Finsupp.embDomain _ 0 - _ = _; simp
  map_add' d e := by
    apply Subtype.ext
    change Finsupp.embDomain _ (d + e) - _ = (_ - _) + (_ - _)
    simp only [Finsupp.embDomain_add,map_add]
    abel

theorem restrict_extend_degreeZero (d : AffinePicard.Div R) :
    restrict k N hn (extendDegreeZero k N hn d).val = d := by
  change restrict k N hn (Finsupp.embDomain (finitePoint k N hn) d - _) = d
  rw [map_sub,restrict_infinity,sub_zero]
  exact Finsupp.comapDomain_embDomain _ _

/-- Classes represented by integral degree-zero Weil divisors on the compact
model, as a subgroup of the full divisor class group. -/
def degreeZeroClasses : AddSubgroup (classGroup k N hn) :=
  (degreeZero k N hn).map (QuotientAddGroup.mk' (principal k N hn).range)

/-- Restriction of degree-zero divisor classes surjects onto the actual Picard
group of the normalized affine chart. -/
theorem degreeZeroClasses_surject :
    Function.Surjective ((classRestriction k N hn).comp (degreeZeroClasses k N hn).subtype) := by
  intro y
  obtain ⟨d,hd⟩ := AffinePicard.picardClass_surjective R (field k N hn) y
  let b := extendDegreeZero k N hn d
  refine ⟨⟨QuotientAddGroup.mk' _ b.val,⟨b.val,b.property,rfl⟩⟩,?_⟩
  change classRestriction k N hn (b.val : classGroup k N hn) = y
  rw [classRestriction,QuotientAddGroup.lift_mk]
  change AffinePicard.picardClass R (field k N hn) (restrict k N hn b.val) = y
  rw [restrict_extend_degreeZero]
  exact hd

/-- Within the degree-zero subgroup, restriction kills precisely the
classes that also have a representative supported on the boundary. -/
theorem degreeZeroClasses_kernel :
    ((classRestriction k N hn).comp (degreeZeroClasses k N hn).subtype).ker =
      ((boundary k N hn).map (QuotientAddGroup.mk' (principal k N hn).range)).comap
        (degreeZeroClasses k N hn).subtype := by
  rw [← localization_exact]
  rfl

end OggCES.J0.CompactWeil
