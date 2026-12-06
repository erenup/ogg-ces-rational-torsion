import OggCES.GammaOneCuspLabelRepresentatives
import OggCES.GammaOneProjectedYangDivisors
import OggCES.GammaOneYangGeometricOrders

/-! # The signed cusp labels are exact coordinates for the projecting lattice -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J0 OggCES.J1.Yang
open scoped MatrixGroups
variable {N : ℕ} [NeZero N]

/-- The entry of the principal divisor at the cusp labelled x/d. -/
theorem label_yangDivisor_order (large : 5 ≤ N) (odd : Odd N) (l : SignedCuspLabel N) (m : exponentLattice N) :
    12*(l.denominator:ℤ)*(yangDivisor odd m).val.val l.cusp.val =
      cuspNumerator N l.denominator l.numerator m.val := by
  rw [yangDivisor_order]
  have e := yang_order_at_fourier_cusp large odd m.val m.property.1 l.matrix
  dsimp only at e
  rw [l.matrix_denominator] at e
  exact e

private theorem bernoulli_separates {d x y : ℕ} (hx : 2*x < d) (hy : 2*y < d)
    (eqn : bernoulliNumerator d x = bernoulliNumerator d y) : x = y := by
  have bound : x+y < d := by omega
  have neg : (x:ℤ)+y-d ≠ 0 := by omega
  have prod : (6:ℤ)*(((x:ℤ)-y)*((x:ℤ)+y-d)) = 0 := by
    unfold bernoulliNumerator at eqn
    linear_combination eqn
  have factors := (mul_eq_zero.mp prod).resolve_left (by decide : (6:ℤ) ≠ 0)
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp factors).resolve_right neg)

/-- Distinct reduced signed labels give distinct geometric Galois orbits. -/
theorem eq_label_of_conjugate (large : 5 ≤ N) (odd : Odd N) (l k : SignedCuspLabel N)
    (related : cuspConjugate N l.cusp.val k.cusp.val) : l=k := by
  have den := denominator_of_conjugate_labels large l k related
  have inx : 1 ∈ indices N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  let m := basisExponent (N:=N) ⟨1,inx⟩
  let D := yangDivisor odd m
  have row (a : SignedCuspLabel N) :
      12*(a.denominator:ℤ)*D.val.val a.cusp.val = bernoulliNumerator a.denominator a.numerator*(12*(N:ℤ)) := by
    have h := label_yangDivisor_order large odd a m
    have up : a.numerator < a.denominator := by have := a.small; omega
    have rem : (a.numerator:ℤ) % (a.denominator:ℤ) = a.numerator :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast up)
    simpa [m,basisExponent,cuspNumerator,singlePower,mul_ite,inx,rem,D] using h
  obtain ⟨σ,e⟩ := related
  have fixed := SemilinearAut.divisor_smul_apply_smul (arithmeticGalois (x1FunctionField N) σ) D.val.val l.cusp.val
  rw [D.property.2 σ,e] at fixed
  have bern : bernoulliNumerator l.denominator l.numerator = bernoulliNumerator k.denominator k.numerator := by
    apply mul_right_cancel₀ (mul_ne_zero (by decide : (12:ℤ) ≠ 0) (Int.natCast_ne_zero.mpr (NeZero.ne N)))
    rw [← row l,← row k,den,fixed]
  rw [den] at bern
  have upper := bernoulli_separates (den ▸ l.small) k.small bern
  cases l
  cases k
  congr

/-- The labels for the nonrational cusp orbits are exactly those having proper denominator. -/
abbrev ProperCuspLabel (N : ℕ) := {l : SignedCuspLabel N // l.denominator ≠ N}

def properLabelOrbit (cop : N.Coprime 6) (l : ProperCuspLabel N) : NonrationalCuspOrbit N :=
  Quotient.mk _ ⟨l.val.cusp,fun fixed ↦ l.property ((label_fixed_iff_denominator cop l.val).mp fixed)⟩

theorem properLabelOrbit_bijective (large : 5 ≤ N) (odd : Odd N) (cop : N.Coprime 6) :
    Function.Bijective (properLabelOrbit cop) := by
  constructor
  · intro l k same
    apply Subtype.ext
    exact eq_label_of_conjugate large odd l.val k.val (Quotient.exact same)
  · intro q
    obtain ⟨l,σ,e⟩ := exists_label_conjugate odd q.out.val
    have nonrat : l.denominator ≠ N := by
      intro full
      have fixed := (label_fixed_iff_denominator cop l).mpr full
      have same := (fixed σ).symm.trans e
      apply q.out.property
      intro τ
      rw [← same,fixed]
    refine ⟨⟨l,nonrat⟩,?_⟩
    exact (Quotient.sound (s:=nonrationalCuspSetoid N) (show cuspConjugate N l.cusp.val q.out.val.val from ⟨σ,e⟩)).trans (Quotient.out_eq q)

end OggCES.J1.Cuspidal

