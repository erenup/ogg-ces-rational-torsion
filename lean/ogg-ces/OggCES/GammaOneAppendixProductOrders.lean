import OggCES.GammaOneAppendixProjectionBridge

/-! # The divisor of the product of all Yang factors at the appendix levels -/

noncomputable section
namespace OggCES.J1.Cuspidal.Appendix

open ModularCurve AlgebraicCurve OggCES.J1.Yang
variable {p : ℕ} [Fact p.Prime]

private abbrev level (p : ℕ) := p=5 ∨ p=7 ∨ p=11
private abbrev scale (p : ℕ) : ℤ := (((p^2-1)/24 : ℕ) : ℤ)

private def expectedOrder (p d : ℕ) : ℤ :=
  if d=1 then scale p else if d=p^2 then -scale p else 0

private def denominator (p : ℕ) (i : Fin 3) : ℕ := ![1,p,p^2] i

private abbrev orderCheck (p : ℕ) := ∀ i : Fin 3, ∀ x : Fin ((p^2+1)/2),
  2*x.val < denominator p i → x.val.Coprime (denominator p i) →
  numerator ((p^2-1)/2) (fun _ ↦ 1) (denominator p i) x.val =
    12*(denominator p i : ℤ)*expectedOrder p (denominator p i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
omit [Fact p.Prime] in
private theorem checked (h : level p) : orderCheck p := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

omit [Fact p.Prime] in
private theorem positive (h : level p) : 5 ≤ p^2 := by rcases h with rfl | rfl | rfl <;> decide

omit [Fact p.Prime] in
private theorem oddSquare (h : level p) : Odd (p^2) := by rcases h with rfl | rfl | rfl <;> decide

set_option maxRecDepth 16384 in
omit [Fact p.Prime] in
private theorem admissibility (h : level p) : YangLattice (p^2) (fun _ ↦ 1) := by
  apply (admissible_iff_yangLattice _ _).mp
  unfold admissible
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- The product of all generalized eta factors at each of the three prime-square levels. -/
def product (h : p=5 ∨ p=7 ∨ p=11) : (x1FunctionField (p^2))ˣ :=
  rationalFunction (p^2) (oddSquare h) _ (admissibility h)

/-- The coefficient of the principal divisor at every signed cusp orbit.
The Fricke and rational orbits have opposite coefficients (N−1)/24, and all
middle coefficients vanish. -/
theorem product_order (h : p=5 ∨ p=7 ∨ p=11) (l : SignedCuspLabel (p^2)) :
    l.cusp.val.ord (rationalFunctionHom (x1FunctionField (p^2)) (product h).val) =
      if l.denominator=1 then (((p^2-1)/24:ℕ):ℤ) else if l.denominator=p^2 then -(((p^2-1)/24:ℕ):ℤ) else 0 := by
  have ord := yang_order_at_fourier_cusp (N:=p^2) (positive h) (oddSquare h) _ (admissibility h) l.matrix
  dsimp only at ord
  rw [l.matrix_denominator] at ord
  change 12*(l.denominator:ℤ)*l.cusp.val.ord (rationalFunctionHom (x1FunctionField (p^2)) (product h).val) =
    cuspNumerator (p^2) l.denominator l.numerator (fun _ ↦ 1) at ord
  rw [← numerator_eq_cuspNumerator] at ord
  have den : ∃ i : Fin 3, denominator p i=l.denominator := by
    obtain ⟨a,ha,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp l.dvd_level
    rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl
    · exact ⟨0,by simpa [denominator] using e.symm⟩
    · exact ⟨1,by simpa [denominator] using e.symm⟩
    · exact ⟨2,by simpa [denominator] using e.symm⟩
  obtain ⟨i,eqn⟩ := den
  have dp : 0 < l.denominator := by have := l.small; omega
  have dN := Nat.le_of_dvd (by have := positive h; omega : 0 < p^2) l.dvd_level
  let x : Fin ((p^2+1)/2) := ⟨l.numerator,by have := l.small; omega⟩
  have eqv := checked h i x (eqn.symm ▸ l.small) (eqn.symm ▸ l.coprime)
  rw [eqn] at eqv
  exact mul_left_cancel₀ (mul_ne_zero (by decide : (12:ℤ) ≠ 0) (Int.natCast_ne_zero.mpr dp.ne')) (ord.trans eqv)

/-- Every noncuspidal place has order zero in the same principal divisor. -/
theorem product_order_off_cusps (h : p=5 ∨ p=7 ∨ p=11) (v : GeometricPlace (p^2))
    (off : 0 ≤ v.ord (geometricJ (p^2))) :
    v.ord (rationalFunctionHom (x1FunctionField (p^2)) (product h).val) = 0 :=
  rationalFunction_open_unit _ (oddSquare h) _ (admissibility h) v off

end OggCES.J1.Cuspidal.Appendix

