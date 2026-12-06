import Std

/-!
# Projected cusp-order lattices at levels 25, 49 and 121

This file proves the three integral lattice descriptions in Appendix A,
check (4), of the attached paper. The input is the Bernoulli formula in
equation (appdiv). Identifying these lattices with projected divisors of
modular units is a separate geometric theorem.
-/

namespace OggCES.J1

/-- Exponents of generalized eta functions, indexed from 1 up to (N-1)/2. -/
abbrev Exponents := Nat → Int

def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumTo f n + f (n + 1)

def admissible (N n : Nat) (m : Exponents) : Prop :=
  12 ∣ sumTo m n ∧ (N : Int) ∣ sumTo (fun g => (g : Int) * g * m g) n

/-- Numerator of `(d / 2) * B₂({xg/d})` with denominator `12 * d`. -/
def bernoulliNumerator (d x g : Nat) : Int :=
  let r : Int := (x * g % d : Nat)
  6 * r * r - 6 * (d : Int) * r + (d : Int) * d

def numerator (n : Nat) (m : Exponents) (d x : Nat) : Int :=
  sumTo (fun g => bernoulliNumerator d x g * m g) n

namespace Level49

/-- Yang's two congruences at level 49. -/
abbrev InLambda (m : Exponents) : Prop := admissible 49 24 m

/-- Coefficients at the four nonrational cusp orbits, in the order Z₀, Z₁, Z₂, Z₃. -/
structure Orders where
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
deriving DecidableEq

/-- The projected Bernoulli divisor equations, with denominators cleared. -/
def HasOrders (m : Exponents) (v : Orders) : Prop :=
  sumTo m 24 = 12 * v.z0 ∧
  numerator 24 m 7 1 = 84 * v.z1 ∧
  numerator 24 m 7 2 = 84 * v.z2 ∧
  numerator 24 m 7 3 = 84 * v.z3

def InProjection (v : Orders) : Prop := ∃ m, InLambda m ∧ HasOrders m v

private theorem orderSum (m : Exponents) (v : Orders) (h : HasOrders m v) :
    v.z0 + v.z1 + v.z2 + v.z3 = 2 * (m 7 + m 14 + m 21 - v.z0) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp [numerator, sumTo, bernoulliNumerator] at h0 h1 h2 h3
  omega

/-- Exponent vector realizing an even-sum vector of orbit coefficients.
The four residue classes ±1, ±2, ±3, 0 give the four independent
unknowns. Moving `t` units of exponent from index 1 to 22 leaves all
four orders unchanged and adjusts the second Yang congruence. -/
private def liftOrders (v : Orders) (s : Int) : Exponents :=
  let t := v.z2 - 2 * v.z1
  fun g =>
    match g with
    | 1  => s + 3*v.z0 + v.z1 - v.z2 - 2*v.z3 - t
    | 2  => s + 3*v.z0 - v.z1 - 2*v.z2 + v.z3
    | 3  => s + 3*v.z0 - 2*v.z1 + v.z2 - v.z3
    | 7  => s + v.z0
    | 22 => t
    | _  => 0

/-- Exact description of the projection in Appendix A, valid for every
integer vector `v`. In particular, this is an index-two sublattice. -/
theorem inProjection_iff (v : Orders) :
    InProjection v ↔ 2 ∣ v.z0 + v.z1 + v.z2 + v.z3 := by
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨_, orderSum m v hm⟩
  · rintro ⟨s, hs⟩
    refine ⟨liftOrders v s, ⟨⟨v.z0, ?_⟩, ⟨v.z0 + (s + v.z0) + 10*(v.z2 - 2*v.z1), ?_⟩⟩,
      ?_, ?_, ?_, ?_⟩ <;>
      simp [liftOrders, sumTo, numerator, bernoulliNumerator] <;> omega

/-- Orbit coefficients of Z₀-Z∞, after forgetting the rational cusps. -/
def z0Multiple (n : Int) : Orders := ⟨n, 0, 0, 0⟩

/-- The class of Z₀ modulo the projection lattice has exact order two. -/
theorem z0_multiple_mem_iff (n : Int) : InProjection (z0Multiple n) ↔ 2 ∣ n := by
  simpa [z0Multiple] using inProjection_iff (z0Multiple n)

/-- The specific unit exponent vector `(1,…,1)` realizes 2 Z₀ on
nonrational orbits. At every rational cusp its order is `-2`, as checked
from the same Bernoulli formula with denominator 588. -/
theorem ones_divisor :
    InLambda (fun _ => 1) ∧ HasOrders (fun _ => 1) (z0Multiple 2) ∧
    ∀ x : Fin 25, x.val % 7 ≠ 0 → numerator 24 (fun _ => 1) 49 x.val = 588 * (-2) := by
  unfold InLambda admissible HasOrders
  set_option maxRecDepth 10000 in decide +kernel

end Level49

namespace Level25

structure Orders where
  z0 : Int
  z1 : Int
  z2 : Int

def HasOrders (m : Exponents) (v : Orders) : Prop :=
  sumTo m 12 = 12 * v.z0 ∧
  numerator 12 m 5 1 = 60 * v.z1 ∧
  numerator 12 m 5 2 = 60 * v.z2

def InProjection (v : Orders) : Prop := ∃ m, admissible 25 12 m ∧ HasOrders m v

/-- Solve the three equations for the exponents at 1, 2 and 5. Moving
`t` from 1 to 11 leaves the orbit orders unchanged and repairs the
square-moment congruence. -/
private def liftOrders (v : Orders) : Exponents :=
  let t := v.z2 - 2*v.z1
  fun g =>
    match g with
    | 1  => 5*v.z0 + 2*v.z1 - 3*v.z2 - t
    | 2  => 5*v.z0 - 3*v.z1 + 2*v.z2
    | 5  => 2*v.z0 + v.z1 + v.z2
    | 11 => t
    | _  => 0

/-- At level 25 the projected lattice is all of ℤ³. -/
theorem inProjection (v : Orders) : InProjection v := by
  refine ⟨liftOrders v, ⟨⟨v.z0, ?_⟩,
    ⟨v.z0 + (2*v.z0 + v.z1 + v.z2) + 5*(v.z2 - 2*v.z1), ?_⟩⟩, ?_, ?_, ?_⟩ <;>
    simp [liftOrders, sumTo, numerator, bernoulliNumerator] <;> omega

end Level25

namespace Level121

structure Orders where
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int

def HasOrders (m : Exponents) (v : Orders) : Prop :=
  sumTo m 60 = 12 * v.z0 ∧
  numerator 60 m 11 1 = 132 * v.z1 ∧
  numerator 60 m 11 2 = 132 * v.z2 ∧
  numerator 60 m 11 3 = 132 * v.z3 ∧
  numerator 60 m 11 4 = 132 * v.z4 ∧
  numerator 60 m 11 5 = 132 * v.z5

def InProjection (v : Orders) : Prop := ∃ m, admissible 121 60 m ∧ HasOrders m v

/-- The coordinate defining the projection lattice modulo 25. -/
def obstruction (v : Orders) :=
  20*v.z0 + 16*v.z1 + 6*v.z2 + 11*v.z3 + 21*v.z4 + v.z5

/-- Sum of the exponents in the two residue classes ±5 modulo 11. -/
private def classFive (m : Exponents) :=
  m 5 + m 6 + m 16 + m 17 + m 27 + m 28 + m 38 + m 39 + m 49 + m 50 + m 60

set_option maxHeartbeats 1600000 in
private theorem obstruction_identity (m : Exponents) (v : Orders) (hm : HasOrders m v) :
    obstruction v = 25*(3*v.z0 + v.z2 + v.z4 - classFive m) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm
  simp [numerator, sumTo, bernoulliNumerator] at h0 h1 h2 h3 h4 h5
  unfold obstruction classFive
  omega

/-- Inverse of the six Bernoulli order equations on the residue classes
±1, ±2, ±3, ±4, ±5 and 0. The integer `s` is the obstruction divided by
25. Moving `t` from index 1 to 56 corrects the square moment. -/
private def liftOrders (v : Orders) (s : Int) : Exponents :=
  let t := v.z2 - 2*v.z1
  fun g =>
    match g with
    | 1  => -16*s + 15*v.z0 + 11*v.z1 + 4*v.z2 + 7*v.z3 + 13*v.z4 - t
    | 2  =>  19*s - 13*v.z0 - 12*v.z1 - 5*v.z2 - 9*v.z3 - 16*v.z4
    | 3  => -11*s + 11*v.z0 +  7*v.z1 + 2*v.z2 + 5*v.z3 + 10*v.z4
    | 4  =>   4*s - v.z0 - 3*v.z1 - v.z2 - v.z3 - 4*v.z4
    | 5  =>    -s + 3*v.z0 + v.z2 + v.z4
    | 11 =>   5*s - 3*v.z0 - 3*v.z1 - v.z2 - 2*v.z3 - 4*v.z4
    | 56 => t
    | _  => 0

/-- The projected lattice at level 121 is the kernel of the indicated
surjection to ℤ/25. Surjectivity follows from coefficient 1 at Z₅. -/
theorem inProjection_iff (v : Orders) : InProjection v ↔ 25 ∣ obstruction v := by
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨_, obstruction_identity m v hm⟩
  · rintro ⟨s, hs⟩
    unfold obstruction at hs
    refine ⟨liftOrders v s, ⟨⟨v.z0, ?_⟩, ⟨v.z0 + liftOrders v s 11 + 26*(v.z2 - 2*v.z1), ?_⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [liftOrders, sumTo, numerator, bernoulliNumerator] <;> omega

/-- In the quotient the class of Z₀ has order 5, and the class of Z₅
has order 25. -/
theorem orbit_orders (n : Int) :
    (InProjection ⟨n,0,0,0,0,0⟩ ↔ 5 ∣ n) ∧
    (InProjection ⟨0,0,0,0,0,n⟩ ↔ 25 ∣ n) := by
  simp only [inProjection_iff, obstruction]
  omega

end Level121

end OggCES.J1
