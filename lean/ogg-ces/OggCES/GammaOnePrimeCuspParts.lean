import OggCES.GammaOnePrimeDivisorDegree

/-! # Separating the two boundary orbits on a geometric prime-level divisor -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation OggCES.J1.GoodHecke

variable {p : ℕ} [Fact p.Prime]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => x1FunctionFieldBar p
local notation "G" => arithmeticGalois (x1FunctionField p)

/-- A divisor supported on individually rational diamond cusps is fixed. -/
theorem stable_of_infinity_support (D : Divisor C E)
    (support : ∀ v ∈ D.support, inInfinityOrbit p v) (σ : GaloisGroup) : G σ • D = D := by
  rw [SemilinearAut.divisor_smul_def]
  refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
  intro v hv
  obtain ⟨d,e⟩ := support v hv
  rw [e]
  exact (Diamond.rational_cusp_image p d _ (infinity_pole p) (infinity_fixed p)).2 σ

theorem open_zero_of_infinity_support (D : Divisor C E)
    (support : ∀ v ∈ D.support, inInfinityOrbit p v) (v : GeometricPlace p)
    (reg : 0 ≤ v.ord (geometricJ p)) : D v = 0 := by
  by_contra nz
  obtain ⟨d,e⟩ := support v (Finsupp.mem_support_iff.mpr nz)
  rw [e,Diamond.order_j,infinity_order_j] at reg
  omega

/-- The part of an arbitrary geometric divisor supported on the rational orbit. -/
def rationalCuspPart (D : Divisor C E) : Divisor C E := by
  classical
  exact D.filter (inInfinityOrbit p)

theorem rationalCuspPart_apply (D : Divisor C E) (v : GeometricPlace p)
    [Decidable (inInfinityOrbit p v)] :
    rationalCuspPart D v = if inInfinityOrbit p v then D v else 0 := by
  classical
  by_cases h : inInfinityOrbit p v <;> simp [rationalCuspPart,h]

theorem rationalCuspPart_support (D : Divisor C E) (v : GeometricPlace p) (h : v ∈ (rationalCuspPart D).support) :
    inInfinityOrbit p v := by
  classical
  by_contra h'
  exact Finsupp.mem_support_iff.mp h (by rw [rationalCuspPart_apply,if_neg h'])

/-- The reduced cycle of the cusps of width p, extracted from the complete polar divisor. -/
def widthPrimeCycle (p : ℕ) [Fact p.Prime] : Divisor C (x1FunctionFieldBar p) :=
  (jPoleDivisor p).mapRange (fun n ↦ if n=(p:ℤ) then (1:ℤ) else 0)
    (if_neg (by exact_mod_cast (Fact.out : p.Prime).ne_zero.symm))

theorem widthPrimeCycle_apply (v : GeometricPlace p) :
    widthPrimeCycle p v = if jPoleDivisor p v = (p:ℤ) then 1 else 0 := by
  rw [widthPrimeCycle,Finsupp.mapRange_apply]

theorem widthPrimeCycle_fixed (σ : GaloisGroup) : G σ • widthPrimeCycle p = widthPrimeCycle p := by
  ext v
  have e := DFunLike.congr_fun (jPoleDivisor_galois (N:=p) σ) v
  rw [SemilinearAut.divisor_smul_apply] at e
  rw [SemilinearAut.divisor_smul_apply,widthPrimeCycle_apply,widthPrimeCycle_apply,e]

theorem widthPrimeCycle_open (v : GeometricPlace p) (h : 0 ≤ v.ord (geometricJ p)) :
    widthPrimeCycle p v = 0 := by
  rw [widthPrimeCycle_apply,jPoleDivisor_apply,max_eq_right (by omega)]
  exact if_neg (by exact_mod_cast (Fact.out : p.Prime).ne_zero.symm)

theorem widthPrimeCycle_rational (d : (ZMod p)ˣ) :
    widthPrimeCycle p (Diamond.pointAction p d • infinityPlace p) = 0 := by
  rw [widthPrimeCycle_apply,jPoleDivisor_apply,Diamond.order_j,infinity_order_j]
  have hp := (Fact.out : p.Prime).two_le
  exact if_neg (by omega)

theorem widthPrimeCycle_degree_ne_zero : (widthPrimeCycle p).degree ≠ 0 := by
  intro z
  have vanish := geometric_effective_degree_zero (widthPrimeCycle p) (fun v ↦ by
    rw [widthPrimeCycle_apply]
    split <;> decide) z
  have atW := DFunLike.congr_fun vanish (primeFrickeCusp p)
  have pos : 0 ≤ (p:ℤ) := Nat.cast_nonneg _
  rw [widthPrimeCycle_apply,jPoleDivisor_apply,primeFrickeCusp_order,neg_neg,max_eq_left pos,if_pos rfl] at atW
  exact (by decide : (1:ℤ) ≠ 0) atW

end OggCES.J1.Cuspidal

