import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! # Squaring units lifted from the special fibre of a mod-four chart -/

noncomputable section
namespace OggCES.DyadicPicard
variable {R S : Type*} [CommRing R] [CommRing S]

/-- On a mod-four chart, lifts of the same residue modulo two have the
same square. This holds for arbitrary affine section rings. -/
theorem equal_squares_of_equal_mod_two (q : R →+* S) (four : (4 : R) = 0)
    (ker : RingHom.ker q ≤ Ideal.span {(2:R)}) {x y : R} (eqn : q x = q y) : x^2 = y^2 := by
  have mem : x-y ∈ RingHom.ker q := by
    change q (x-y) = 0
    rw [map_sub, eqn, sub_self]
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (ker mem)
  have add : x = y+2*a := by rw [← ha]; ring
  calc
    x^2 = y^2 + 4*(y*a+a^2) := by rw [add]; ring
    _ = y^2 := by rw [four, zero_mul, add_zero]

/-- Along a surjective reduction with kernel contained in (2), any lift
of a special-fibre unit is a unit of the mod-four chart. -/
theorem isUnit_of_unit_mod_two (q : R →+* S) (surj : Function.Surjective q) (four : (4:R) = 0)
    (ker : RingHom.ker q ≤ Ideal.span {(2:R)}) (x : R) (hx : IsUnit (q x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := surj (hx.unit⁻¹ : Sˣ).val
  have one : q (x*y) = q 1 := by rw [map_mul, hy, map_one]; exact hx.mul_val_inv
  have h := equal_squares_of_equal_mod_two q four ker one
  rw [one_pow, pow_two] at h
  exact isUnit_iff_exists_inv.mpr ⟨y*(x*y), by rw [← mul_assoc, h]⟩

/-- If t is a frame change and the two correcting units match after
reduction, division by their squares makes the square coefficients agree
on the whole mod-four overlap. -/
theorem correct_square_coefficients_mod_four (q : R →+* S) (four : (4:R) = 0)
    (ker : RingHom.ker q ≤ Ideal.span {(2:R)}) (t u v a b : Rˣ) (square : u = t^2*v)
    (fibre : q a.val = q t.val * q b.val) : u/a^2 = v/b^2 := by
  have matchSq : a^2 = (t*b)^2 := by
    apply Units.ext
    exact equal_squares_of_equal_mod_two q four ker (by simpa only [Units.val_mul, map_mul] using fibre)
  rw [div_eq_div_iff_mul_eq_mul, square, matchSq, mul_pow]
  ac_rfl

end OggCES.DyadicPicard
