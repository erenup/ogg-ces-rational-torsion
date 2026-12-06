import OggCES.GammaOneYangOrbitLabels
import OggCES.GammaOneAppendixBernoulliCoordinates

/-! # The divisor of the product of all Yang factors at level 49 -/

noncomputable section
namespace OggCES.J1.Cuspidal.At49

open OggCES.J1.Yang ModularCurve AlgebraicCurve
local notation "ι" => rationalFunctionHom (x1FunctionField 49)

private theorem ones_admissible : YangLattice 49 (fun _ ↦ 1) :=
  (admissible_iff_yangLattice 49 _).mp Level49.ones_divisor.1

/-- The product of the 24 Yang factors at level 49. -/
def allFactors : (x1FunctionField 49)ˣ := rationalFunction 49 (by decide) _ ones_admissible

/-- The product has order 2 on the Fricke orbit, order −2 on the rational
cusps and zero on the intermediate orbits. -/
theorem allFactors_order (l : SignedCuspLabel 49) :
    l.cusp.val.ord (ι allFactors.val) = if l.denominator=1 then 2 else if l.denominator=49 then -2 else 0 := by
  have h := yang_order_at_fourier_cusp (N:=49) (by decide) (by decide) _ ones_admissible l.matrix
  dsimp only at h
  rw [l.matrix_denominator] at h
  change 12*(l.denominator:ℤ)*l.cusp.val.ord (ι allFactors.val) =
    cuspNumerator 49 l.denominator l.numerator (fun _ ↦ 1) at h
  rw [← numerator_eq_cuspNumerator] at h
  change 12*(l.denominator:ℤ)*l.cusp.val.ord (ι allFactors.val) = numerator 24 (fun _ ↦ 1) l.denominator l.numerator at h
  obtain ⟨h0,h1,h2,h3⟩ := Level49.ones_divisor.2.1
  change sumTo (fun _ ↦ 1) 24 = 12*2 at h0
  change numerator 24 (fun _ ↦ 1) 7 1 = 84*0 at h1
  change numerator 24 (fun _ ↦ 1) 7 2 = 84*0 at h2
  change numerator 24 (fun _ ↦ 1) 7 3 = 84*0 at h3
  have kind : l.denominator = 1 ∨ l.denominator = 7 ∨ l.denominator = 49 := by
    obtain ⟨a,le,eqn⟩ := (Nat.dvd_prime_pow (p:=7) (m:=2) (by decide)).mp l.dvd_level
    rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl
    · exact Or.inl eqn
    · exact Or.inr (Or.inl eqn)
    · exact Or.inr (Or.inr eqn)
  have bound := l.small
  rcases kind with one|seven|full
  · have x : l.numerator=0 := by omega
    rw [one,x,numerator_zero_one,h0] at h
    norm_num at h
    rw [if_pos one]
    omega
  · have cp := l.coprime
    have pos : 0 < l.numerator := by
      by_contra! zero
      have z : l.numerator=0 := by omega
      rw [z,seven] at cp
      exact (by decide : ¬ Nat.Coprime 0 7) cp
    have xs : l.numerator=1 ∨ l.numerator=2 ∨ l.numerator=3 := by omega
    rw [seven] at h
    rw [if_neg (by omega : l.denominator ≠ 1),if_neg (by omega : l.denominator ≠ 49)]
    rcases xs with x|x|x
    · rw [x,h1] at h
      norm_num at h
      omega
    · rw [x,h2] at h
      norm_num at h
      omega
    · rw [x,h3] at h
      norm_num at h
      omega
  · have x : l.numerator < 25 := by omega
    have nz : l.numerator%7 ≠ 0 := by
      intro z
      have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero z) (show 7 ∣ l.denominator from full.symm ▸ (by decide : 7 ∣ 49))
      rw [l.coprime.gcd_eq_one] at d
      exact (by decide : ¬7 ∣ 1) d
    have o := Level49.ones_divisor.2.2 ⟨l.numerator,x⟩ nz
    change numerator 24 (fun _ ↦ 1) 49 l.numerator = 588*(-2) at o
    rw [full,o] at h
    norm_num at h
    rw [if_neg (by omega : l.denominator ≠ 1),if_pos full]
    omega

/-- The entire divisor, including all geometric cusps, is even. -/
theorem allFactors_even (v : GeometricPlace 49) : (2:ℤ) ∣ v.ord (ι allFactors.val) := by
  by_cases pole : v.ord (geometricJ 49) < 0
  · obtain ⟨l,σ,e⟩ := exists_label_conjugate (N:=49) (by decide) ⟨v,pole⟩
    have fixed := (mem_range_rationalFunctionHom_iff _ _).mp (show ι allFactors.val ∈ (rationalFunctionHom (x1FunctionField 49)).range from ⟨_,rfl⟩) σ
    have h := SemilinearAut.ord_smul (arithmeticGalois (x1FunctionField 49) σ) l.cusp.val (ι allFactors.val)
    rw [e,fixed,allFactors_order] at h
    rw [h]
    split_ifs <;> decide
  · rw [show v.ord (ι allFactors.val) = 0 from rationalFunction_open_unit 49 (by decide) _ ones_admissible v (le_of_not_gt pole)]
    exact dvd_zero _

end OggCES.J1.Cuspidal.At49

