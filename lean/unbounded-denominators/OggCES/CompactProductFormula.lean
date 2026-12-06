module

public import OggCES.BoundaryNormComparison
public import OggCES.ReciprocalNormDegree

/-! The global product formula on the smooth, proper normal Fourier curve,
obtained by norms down to the two charts of the projective j-line. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CompactWeil
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NormalizedCharts GlobalTate
open scoped Polynomial RatFunc
variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field k N hn
local notation "S" => reciprocalChart k N hn
local notation "C" => model k N hn
attribute [local instance] GlobalTate.ratAlg GlobalTate.finiteField

theorem boundary_principal_degree (u : Additive (C).functionFieldˣ) :
    affineDegree k S (boundaryDivisor k N hn (principal k N hn u)) =
      -(Algebra.norm (RatFunc k) (modelFunctionField k N hn u.toMul.val)).intDegree := by
  let x := modelFunctionField k N hn u.toMul.val
  have hx : x ≠ 0 := by simp [x]
  have b := @boundary_degree_eq_push k _ _ N hn (ReciprocalNormDegree.invRingAlg k N hn)
    (ReciprocalNormDegree.invFiniteRing k N hn) (ReciprocalNormDegree.invConstantTower k N hn)
    (ReciprocalNormDegree.polynomialToRing_X k N hn) u
  exact b.trans (ReciprocalNormDegree.push_order k N hn x hx)

/-- Every principal Weil divisor on the actual proper normalized Fourier
curve has zero degree, with intrinsic orders and scheme residue degrees. -/
theorem principal_divisor_degree_zero (u : Additive (C).functionFieldˣ) :
    degree (modelToConstants k N hn) (principal k N hn u) = 0 := by
  rw [degree_principal_with_boundary,boundary_principal_degree,add_neg_cancel]

/-- Degree on divisor classes, induced by residue-field degrees. -/
def classDegree : classGroup k N hn →+ ℤ :=
  QuotientAddGroup.lift _ (degree (modelToConstants k N hn)) (by
    rintro _ ⟨u,rfl⟩
    exact principal_divisor_degree_zero k N hn u)

theorem degreeZeroClasses_eq_ker : degreeZeroClasses k N hn = (classDegree k N hn).ker := by
  ext c
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (principal k N hn).range c
  constructor
  · rintro ⟨b,hb,eq⟩
    change classDegree k N hn _ = 0
    rw [← eq]
    exact hb
  · intro hd
    exact ⟨d,hd,rfl⟩

/-- Every torsion divisor class lies in the degree-zero subgroup. -/
theorem torsion_degree_zero {c : classGroup k N hn} {n : ℕ} (hn₀ : n ≠ 0) (hc : n • c = 0) :
    c ∈ degreeZeroClasses k N hn := by
  rw [degreeZeroClasses_eq_ker,AddMonoidHom.mem_ker]
  have h := congrArg (classDegree k N hn) hc
  rw [map_nsmul,map_zero,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn₀)

/-- The kernel of restriction among degree-zero classes consists exactly
of the classes of degree-zero divisors supported above infinity. -/
theorem degreeZero_boundary_exact :
    degreeZeroClasses k N hn ⊓ (classRestriction k N hn).ker =
      (degreeZero k N hn ⊓ boundary k N hn).map (QuotientAddGroup.mk' (principal k N hn).range) := by
  rw [degreeZeroClasses_eq_ker,localization_exact]
  ext c
  constructor
  · rintro ⟨hc,⟨b,hb,rfl⟩⟩
    exact ⟨b,⟨hc,hb⟩,rfl⟩
  · rintro ⟨b,⟨hd,hb⟩,rfl⟩
    exact ⟨hd,⟨b,hb,rfl⟩⟩

def classDegreeSection : ℤ →+ classGroup k N hn :=
  (QuotientAddGroup.mk' (principal k N hn).range).comp (sectionDegree k N hn)

@[simp] theorem classDegree_section (n : ℤ) : classDegree k N hn (classDegreeSection k N hn n) = n :=
  degree_section k N hn n

end OggCES.J0.CompactWeil
