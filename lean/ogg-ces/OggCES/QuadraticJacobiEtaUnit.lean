import OggCES.TowerAnalyticSquareCharacter
import OggCES.EtaCubeJacobiCharacter
import OggCES.QuadraticJacobiConductor
import OggCES.QuadraticCharacterRealization

/-! # Rational eta units realizing all even quadratic characters of an odd level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open CongruenceFourier CongruenceSubgroup IntegralFourier FourierDivisor CubicCharacter
  UpperHalfPlane ModularForm PadicDisc TernaryUnits LargePrime
open scoped MatrixGroups Manifold

private theorem eta_cube_holomorphic {t : ℕ} (tp : 0 < t) :
    MDiff (fun z : ℍ ↦ etaRatio t z ^ 3) := by
  let r := fun d ↦ ((3 : ℕ) : ℤ) * pair 1 t d
  have one := Nat.mem_divisors.mpr ⟨one_dvd t, tp.ne'⟩
  have top := Nat.mem_divisors.mpr ⟨dvd_refl t, tp.ne'⟩
  have shape (z : ℍ) : etaProduct t r z = etaRatio t z ^ 3 := by
    simpa only [r, etaRatio, Nat.cast_one, one_mul, zpow_natCast] using pair_product one top ((3 : ℕ) : ℤ) z
  exact (funext shape) ▸ etaProduct_holomorphic t r

private theorem quartic_power_at_split_index {t : ℕ} (split : t % 4 = 1) (q : ℕ) :
    (Complex.I ^ q) ^ ((1 - (t : ℤ)) / 2) = ((-1 : ℂ) ^ q) ^ ((t - 1) / 4) := by
  let e := (t - 1) / 4
  have neg : (1 - (t : ℤ)) / 2 = -((2 * e : ℕ) : ℤ) := by dsimp [e]; omega
  change _ = ((-1 : ℂ) ^ q) ^ e
  rw [neg, zpow_neg, zpow_natCast, pow_mul, ← pow_mul Complex.I q 2, Nat.mul_comm q 2, pow_mul,
    Complex.I_sq, ← inv_pow, ← inv_pow, inv_neg, inv_one]

/-- At any positive level congruent to one modulo four, the rational
unit (η(z)/η(tz))⁶ realizes its Jacobi character. The analytic cube
determines the character of an actual square root in the arithmetic tower. -/
theorem quadraticUnit_jacobi {t : ℕ} [NeZero t] (split : t % 4 = 1) :
    HasQuadraticUnit (NeZero.pos t) (jacobiUnits t tower) := by
  have tp := NeZero.pos t
  obtain ⟨u, ⟨j, shape, embed⟩, unit, _, zero⟩ := split_sixth_eta_unit tp split
  have div : Allowed (openDivisor tp.ne') 2 u := ⟨0, by rw [unit, nsmul_zero]⟩
  obtain ⟨y, py⟩ := tower_square_of_zero_pattern tp u div zero
  obtain ⟨i, hi⟩ := TowerGenerator.value_surjective y
  have square : i.value ^ 2 = j.value := by rw [hi, py]; exact embed.symm
  let H := fun z : ℍ ↦ etaRatio t z ^ 3
  have shapeH : j.f = fun z ↦ H z ^ 2 := by
    rw [shape]
    funext z
    change etaRatio t z ^ 6 = (etaRatio t z ^ 3) ^ 2
    rw [← pow_mul]
  let e := (t - 1) / 4
  have odd : Odd t := Nat.odd_iff.mpr (by omega)
  refine ⟨u, y, e, unit, zero, py, ?_⟩
  intro g
  let q := (quarticExponent g.val).val
  let s : ℤ := ((-1 : ℤ) ^ q) ^ e * jacobiSym (g.val 1 1) t
  have law (w : ℍ) : H (g.val • w) = (s : ℂ) * H w := by
    have act := eta_cube_jacobi_transformation odd g w
    rw [etaCubeJacobiCharacter_value, quartic_power_at_split_index split] at act
    simpa only [H, s, q, e, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using act
  have act := modularSlash_of_analytic_square i j (eta_cube_holomorphic tp) square shapeH g.val s law
  rw [hi] at act
  rw [act, jacobiUnits_intCast (g.val 1 1) (diagonalUnit t g) rfl]
  change (s : tower) * y = ((-1 : tower) ^ q) ^ e * (jacobiSym (g.val 1 1) t : tower) * y
  simp only [s, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- At every positive odd level every even quadratic Dirichlet character
is realized, using the eta unit of a divisor congruent to one modulo four. -/
theorem quadraticUnit_of_even {N : ℕ} (np : 0 < N) (odd : Odd N) (χ : (ZMod N)ˣ →* towerˣ)
    (central : χ (-1) = 1) (sq : ∀ u, χ u ^ 2 = 1) : HasQuadraticUnit np χ := by
  let : CharZero PuiseuxAmbient := charZero_of_injective_ringHom
    (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective
  let : CharZero tower := tower.subtype.charZero
  obtain ⟨d, dvd, split, eqn⟩ := even_quadratic_jacobi_divisor np odd χ central sq
  let : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  rw [eqn]
  exact quadraticUnit_pull d.property np dvd (quadraticUnit_jacobi (t := (d : ℕ)) split)

end OggCES.J0.DyadicCharacter

