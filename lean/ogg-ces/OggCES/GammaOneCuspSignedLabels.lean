import OggCES.GammaOneYangResiduePatterns
import OggCES.DeterminantLifts

/-! # Signed labels for rational orbits of primitive cusp columns -/

noncomputable section
namespace OggCES.J1.Cuspidal

open OggCES.J1.Yang
open scoped MatrixGroups

/-- A reduced fraction in the half-interval [0,1/2) whose denominator divides N. -/
structure SignedCuspLabel (N : ℕ) where
  denominator : ℕ
  dvd_level : denominator ∣ N
  numerator : ℕ
  small : 2*numerator < denominator
  coprime : numerator.Coprime denominator

namespace SignedCuspLabel
variable {N : ℕ} [NeZero N]

def code (l : SignedCuspLabel N) : ℕ := l.numerator*(N/l.denominator)

private theorem scale_pos (l : SignedCuspLabel N) : 0 < N/l.denominator :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) l.dvd_level) (by have := l.small; omega)

omit [NeZero N] in
private theorem scale_eq_gcd (l : SignedCuspLabel N) : l.code.gcd N = N/l.denominator := by
  let m := N/l.denominator
  have prod : l.denominator*m = N := Nat.mul_div_cancel' l.dvd_level
  calc
    l.code.gcd N = (l.numerator*m).gcd (l.denominator*m) := by rw [prod]; rfl
    _ = m := by rw [Nat.gcd_mul_right,l.coprime.gcd_eq_one]; simp

private theorem code_injective : Function.Injective (code (N:=N)) := by
  intro l k eqn
  have m : N/l.denominator = N/k.denominator := by rw [← scale_eq_gcd,← scale_eq_gcd,eqn]
  have d : l.denominator = k.denominator := by
    apply Nat.eq_of_mul_eq_mul_right (scale_pos l)
    calc
      l.denominator * (N/l.denominator) = N := Nat.mul_div_cancel' l.dvd_level
      _ = k.denominator * (N/l.denominator) := by rw [m,Nat.mul_div_cancel' k.dvd_level]
  have a : l.numerator = k.numerator := by
    apply Nat.eq_of_mul_eq_mul_right (scale_pos l)
    simpa only [code,← m] using eqn
  cases l
  cases k
  congr

/-- At odd level the possible nonzero codes lie between one and (N−1)/2. -/
def index (l : SignedCuspLabel N) : Option {a : ℕ // a ∈ indices N} :=
  if z : l.code = 0 then none else some ⟨l.code,by
    have h := Nat.mul_lt_mul_of_pos_right l.small (scale_pos l)
    rw [Nat.mul_div_cancel' l.dvd_level] at h
    change 2*l.numerator*(N/l.denominator) < N at h
    change l.code ∈ Finset.Icc 1 ((N-1)/2)
    rw [Finset.mem_Icc]
    dsimp [code] at z ⊢
    rw [Nat.mul_assoc] at h
    omega⟩

private theorem read_index (l : SignedCuspLabel N) :
    ((l.index.map Subtype.val).getD 0) = l.code := by
  by_cases z : l.code = 0 <;> simp [index,z]

theorem index_injective : Function.Injective (index (N:=N)) := by
  intro l k eqn
  apply code_injective
  rw [← read_index,← read_index,eqn]

end SignedCuspLabel

/-- Every primitive column at odd level can be signed so that its lower entry
is a unit times the denominator and its upper entry reduces to the numerator. -/
theorem exists_signed_cusp_label {N : ℕ} [NeZero N] (odd : Odd N) (g : SL(2,ℤ)) :
    ∃ l : SignedCuspLabel N, ∃ h : SL(2,ℤ), ∃ u : (ZMod N)ˣ, (h = g ∨ h = -g) ∧
      (h 0 0 : ZMod l.denominator) = l.numerator ∧ (h 1 0 : ZMod N) = u.val*l.denominator := by
  obtain ⟨d,hd,_,⟨u,rfl⟩,lower⟩ := ZMod.eq_unit_mul_divisor (g 1 0 : ZMod N)
  have dp := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
  by_cases d1 : d=1
  · subst d
    exact ⟨⟨1,hd,0,by decide,by decide⟩,g,u,Or.inl rfl,Subsingleton.elim _ _,lower⟩
  let : NeZero d := ⟨dp.ne'⟩
  let : Fact (1<d) := ⟨by omega⟩
  let a := (g 0 0 : ZMod d)
  have zero : (g 1 0 : ZMod d) = 0 := by
    simpa only [map_intCast,map_mul,map_natCast,ZMod.natCast_self,mul_zero] using
      congrArg (ZMod.castHom hd (ZMod d)) lower
  have det := congrArg (Int.castRingHom (ZMod d)) ((Matrix.det_fin_two g.val).symm.trans g.property)
  have unit : IsUnit a := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(g 1 1 : ZMod d),?_⟩
    simpa only [map_sub,map_mul,map_one,Int.coe_castRingHom,zero,mul_zero,sub_zero] using det
  have off : ¬ d ∣ a.val := fun divides ↦ unit.ne_zero ((ZMod.natCast_zmod_val a).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr divides))
  obtain ⟨bounds,sign⟩ := representative_spec (odd.of_dvd_nat hd) off
  let t := representative d a.val
  have half : 2*t < d := by
    have b := Finset.mem_Icc.mp (show t ∈ Finset.Icc 1 ((d-1)/2) from bounds)
    omega
  rw [ZMod.natCast_zmod_val] at sign
  rcases sign with plus | minus
  · have cp := (ZMod.isUnit_iff_coprime t d).mp (plus ▸ unit)
    exact ⟨⟨d,hd,t,half,cp⟩,g,u,Or.inl rfl,plus,lower⟩
  · have neg : -a = (t : ZMod d) := neg_eq_iff_eq_neg.mpr minus
    have cp := (ZMod.isUnit_iff_coprime t d).mp (neg ▸ unit.neg)
    refine ⟨⟨d,hd,t,half,cp⟩,-g,-u,Or.inr rfl,?_,?_⟩
    · simpa only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,Int.cast_neg] using neg
    · change ((-(g 1 0) : ℤ) : ZMod N) = (-u).val*d
      rw [Int.cast_neg,lower,Units.val_neg,neg_mul]

end OggCES.J1.Cuspidal

