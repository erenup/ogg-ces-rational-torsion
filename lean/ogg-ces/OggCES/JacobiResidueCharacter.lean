import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Int.Order.Units

/-! # The Jacobi symbol on residue units -/

noncomputable section
namespace OggCES.J0.DyadicCharacter

private theorem jacobi_val_intCast (N : ℕ) [NeZero N] (d : ℤ) :
    jacobiSym ((d : ZMod N).val : ℤ) N = jacobiSym d N := by
  rw [ZMod.val_intCast]
  exact (jacobiSym.mod_left d N).symm

/-- The Jacobi symbol as a multiplicative map on residue classes. -/
def jacobiResidue (N : ℕ) [NeZero N] : ZMod N →* ℤ where
  toFun x := jacobiSym x.val N
  map_one' := by
    simpa only [Int.cast_one] using (jacobi_val_intCast N 1).trans (jacobiSym.one_left N)
  map_mul' x y := by
    have eqn : (((x.val : ℤ) * y.val : ℤ) : ZMod N) = x * y := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← eqn, jacobi_val_intCast, jacobiSym.mul_left]

/-- The quadratic character of residue units obtained from the Jacobi symbol. -/
def jacobiUnits (N : ℕ) [NeZero N] (K : Type*) [Field K] : (ZMod N)ˣ →* Kˣ :=
  (Units.map (Int.castRingHom K).toMonoidHom).comp (Units.map (jacobiResidue N))

theorem jacobiUnits_intCast {N : ℕ} [NeZero N] {K : Type*} [Field K]
    (d : ℤ) (u : (ZMod N)ˣ) (eqn : (d : ZMod N) = (u : ZMod N)) :
    (jacobiUnits N K u : K) = (jacobiSym d N : K) := by
  change (jacobiSym u.val.val N : K) = _
  rw [← eqn, jacobi_val_intCast]

theorem jacobiUnits_sq {N : ℕ} [NeZero N] (K : Type*) [Field K] (u : (ZMod N)ˣ) :
    jacobiUnits N K u ^ 2 = 1 := by
  let h := Units.map (Int.castRingHom K).toMonoidHom
  change h (Units.map (jacobiResidue N) u) ^ 2 = 1
  rw [← map_pow, Int.units_sq, map_one]

/-- Multiplying denominators multiplies their characters after inflation.
This also holds when the two denominators share a prime factor. -/
theorem jacobiUnits_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)] (K : Type*) [Field K] :
    jacobiUnits (a * b) K =
      (jacobiUnits a K).comp (ZMod.unitsMap (dvd_mul_right a b)) *
      (jacobiUnits b K).comp (ZMod.unitsMap (dvd_mul_left b a)) := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  let n : ℤ := u.val.val
  have eqn : (n : ZMod (a * b)) = u.val := by simp only [n, Int.cast_natCast, ZMod.natCast_zmod_val]
  have proj {m : ℕ} (d : m ∣ a * b) : (n : ZMod m) = (ZMod.unitsMap d u : ZMod m) := by
    change (n : ZMod m) = ZMod.castHom d (ZMod m) u.val
    rw [← eqn, map_intCast]
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul]
  rw [jacobiUnits_intCast n u eqn, jacobiUnits_intCast n _ (proj (dvd_mul_right a b)),
    jacobiUnits_intCast n _ (proj (dvd_mul_left b a)), jacobiSym.mul_right' n (NeZero.ne a) (NeZero.ne b),
    Int.cast_mul]

end OggCES.J0.DyadicCharacter

