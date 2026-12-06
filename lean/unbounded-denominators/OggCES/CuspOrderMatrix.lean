module

public import OggCES.EtaCusps
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Totient

/-! # The eta order matrix on the positive divisors of the level

The divisibility incidence matrix factors the gcd matrix through the diagonal
matrix of Euler totients. Schur's product theorem then gives nonsingularity
of its entrywise square. The order matrix of the dilated discriminants has
this square as its middle factor. -/

@[expose] public section

noncomputable section

namespace OggCES.J0

open Matrix
open scoped MatrixOrder MatrixGroups BigOperators

/-- The positive divisors of the level, indexing cusp denominators and dilations. -/
abbrev LevelDivisors (N : ℕ) := ↥N.divisors

private def incidence (N : ℕ) : Matrix (LevelDivisors N) (LevelDivisors N) ℝ :=
  fun c k ↦ if k.val ∣ c.val then 1 else 0

private theorem incidence_det_ne_zero (N : ℕ) : (incidence N).det ≠ 0 := by
  have tri : (incidence N).IsLowerTriangular := by
    intro c k h
    have hlt : c.val < k.val := h
    exact ite_eq_right fun hkc ↦ hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors c.property) hkc)
  apply tri.det_ne_zero_iff.mpr
  intro c
  simp [Matrix.diag, incidence]

private def gcdMatrix (N : ℕ) : Matrix (LevelDivisors N) (LevelDivisors N) ℝ :=
  fun c d ↦ c.val.gcd d.val

private theorem gcdMatrix_posDef (N : ℕ) (hN : 0 < N) : (gcdMatrix N).PosDef := by
  let φ (d : LevelDivisors N) : ℝ := d.val.totient
  have hdiag : (Matrix.diagonal φ).PosDef := by
    apply Matrix.PosDef.diagonal
    intro d
    dsimp only [φ]
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors d.property)
  have hunit : IsUnit (incidence N) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (incidence_det_ne_zero N))
  have hf : incidence N * diagonal φ * (incidence N)ᴴ = gcdMatrix N := by
    ext c d
    let g := c.val.gcd d.val
    have hg : g ∣ N := (Nat.gcd_dvd_left ..).trans (Nat.mem_divisors.mp c.property).1
    calc
      _ = ∑ k : LevelDivisors N, if k.val ∣ g then (k.val.totient : ℝ) else 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, incidence, φ]
        by_cases hc : k.val ∣ c.val <;> by_cases hd : k.val ∣ d.val <;>
          simp [g, Nat.dvd_gcd_iff, hc, hd]
      _ = ∑ k ∈ N.divisors, if k ∣ g then (k.totient : ℝ) else 0 :=
        Finset.sum_coe_sort N.divisors (fun k ↦ if k ∣ g then (k.totient : ℝ) else 0)
      _ = ∑ k ∈ g.divisors, (k.totient : ℝ) := by
        rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hN.ne' hg]
      _ = gcdMatrix N c d := by
        change _ = (g : ℝ)
        exact_mod_cast Nat.sum_totient g
  rw [← hf]
  exact hdiag.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hunit)

/-- The squared gcd kernel has full rank over the rationals. -/
theorem gcdSquare_det_ne_zero (N : ℕ) (hN : 0 < N) :
    Matrix.det (fun c d : LevelDivisors N ↦ (c.val.gcd d.val : ℚ)^2) ≠ 0 := by
  let A : Matrix (LevelDivisors N) (LevelDivisors N) ℚ := fun c d ↦ (c.val.gcd d.val : ℚ)^2
  let G := gcdMatrix N
  have hG := gcdMatrix_posDef N hN
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (hG.hadamard hG).isUnit
  have hm : (algebraMap ℚ ℝ).mapMatrix A = G.hadamard G := by
    ext c d
    change (algebraMap ℚ ℝ) ((c.val.gcd d.val : ℚ)^2) =
      (c.val.gcd d.val : ℝ) * (c.val.gcd d.val : ℝ)
    simp [sq]
  intro h
  have hz : (algebraMap ℚ ℝ) A.det = 0 := by rw [show A.det = 0 from h, map_zero]
  rw [RingHom.map_det, hm] at hz
  exact hu.ne_zero hz

/-- Orders of Δ(dz) at cusps of denominator c in the least Γ₀(N) periods.
The corresponding matrix for η(dz) is obtained by division by 24. -/
def etaCuspOrderMatrix (N : ℕ) : Matrix (LevelDivisors N) (LevelDivisors N) ℚ :=
  fun c d ↦ ((N / N.gcd (c.val ^ 2) : ℕ) : ℚ) * (c.val.gcd d.val : ℚ)^2 / d.val

/-- Nonsingularity of the rational eta cusp order matrix for every positive level. -/
theorem etaCuspOrderMatrix_det_ne_zero (N : ℕ) (hN : 0 < N) : (etaCuspOrderMatrix N).det ≠ 0 := by
  let w (c : LevelDivisors N) : ℚ := (N / N.gcd (c.val^2) : ℕ)
  let D (d : LevelDivisors N) : ℚ := (d.val : ℚ)⁻¹
  let A : Matrix (LevelDivisors N) (LevelDivisors N) ℚ := fun c d ↦ (c.val.gcd d.val : ℚ)^2
  have hf : etaCuspOrderMatrix N = diagonal w * A * diagonal D := by
    ext c d
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  rw [hf, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ ↦ ?_)
    (gcdSquare_det_ne_zero N hN)) (Finset.prod_ne_zero_iff.mpr fun d _ ↦ ?_)
  · have hw := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N (c.val^2)))
      (Nat.gcd_pos_of_pos_left _ hN)
    dsimp only [w]
    exact_mod_cast hw.ne'
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.property).ne')

/-- The change of basis taking infinity to the cusp 1/c. -/
def denominatorCusp (c : ℕ) : SL(2,ℤ) :=
  ⟨!![1, 0; (c : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

/-- At the cusp 1/c the rational matrix entry is the integral order in
the minimal-width parameter. In particular the divisions in the formula are exact. -/
theorem etaCuspOrderMatrix_entry (N : ℕ) (c d : LevelDivisors N) :
    etaCuspOrderMatrix N c d =
      (dilatedCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) d.val
        (denominatorCusp c.val) : ℚ) := by
  let W := N / N.gcd (c.val^2)
  have hcd : N ∣ W*c.val^2 := by
    calc
      N = W*N.gcd (c.val^2) := (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
      _ ∣ W*c.val^2 := Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right ..)
  have hd : d.val ∣ W*d.val.gcd (c.val^2) :=
    Nat.dvd_mul_gcd_iff_dvd_mul.mpr ((Nat.mem_divisors.mp d.property).1.trans hcd)
  have hd' : d.val ∣ W*(d.val.gcd c.val)^2 :=
    hd.trans (Nat.mul_dvd_mul_left W gcd_pow_right_dvd_pow_gcd)
  have hbot : ((denominatorCusp c.val) 1 0).natAbs = c.val := by
    change (c.val : ℤ).natAbs = c.val
    exact Int.natAbs_natCast _
  rw [dilatedCuspOrder_eq_gcd _ _ (Nat.pos_of_mem_divisors d.property)]
  simp only [gammaZeroCuspWidth, hbot]
  change (W : ℚ) * (c.val.gcd d.val : ℚ)^2 / d.val = ((W*(d.val.gcd c.val)^2 / d.val : ℕ) : ℚ)
  rw [Nat.cast_div hd' (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.property).ne')]
  simp [Nat.gcd_comm]

/-- The integral matrix of the actual minimal-width orders of Δ(dz). -/
def integralCuspOrders (N : ℕ) : Matrix (LevelDivisors N) (LevelDivisors N) ℤ :=
  fun c d ↦ dilatedCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) d.val
    (denominatorCusp c.val)

theorem integralCuspOrders_det_ne_zero (N : ℕ) (hN : 0 < N) : (integralCuspOrders N).det ≠ 0 := by
  have hmap : (Int.castRingHom ℚ).mapMatrix (integralCuspOrders N) = etaCuspOrderMatrix N := by
    ext c d
    rw [etaCuspOrderMatrix_entry]
    change ((↑(dilatedCuspOrder ..) : ℤ) : ℚ) = _
    simp
  intro h
  apply etaCuspOrderMatrix_det_ne_zero N hN
  rw [← hmap, ← RingHom.map_det, h, map_zero]

/-- A single positive multiple, depending only on N, puts every integral
cusp-order vector in the image of the integral order matrix. -/
theorem exists_multiple_cuspOrders (N : ℕ) (hN : 0 < N) :
    ∃ m : ℤ, 0 < m ∧ ∀ y : LevelDivisors N → ℤ, ∃ a : LevelDivisors N → ℤ,
      (integralCuspOrders N) *ᵥ a = m • y := by
  let A := integralCuspOrders N
  have hdet : A.det ≠ 0 := integralCuspOrders_det_ne_zero N hN
  refine ⟨A.det ^ 2, sq_pos_of_ne_zero hdet, fun y ↦ ⟨A.adjugate *ᵥ (A.det • y), ?_⟩⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, sq]

/-- Multiplying the integral matrix by the exponent vector gives exactly
the cusp order used in the meromorphic expansion theorem. -/
theorem integralCuspOrders_mulVec (N : ℕ) (a : ℕ → ℤ) (c : LevelDivisors N) :
    ((integralCuspOrders N) *ᵥ (fun d ↦ a d.val)) c =
      etaCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) N a (denominatorCusp c.val) := by
  exact Finset.sum_coe_sort N.divisors
    (fun d ↦ (dilatedCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) d
      (denominatorCusp c.val) : ℤ) * a d)

/-- The minimal-width orders at one cusp of each denominator determine all
exponents on the divisors of N. -/
theorem etaCuspOrder_injective (N : ℕ) (hN : 0 < N) (a b : ℕ → ℤ)
    (h : ∀ c : LevelDivisors N,
      etaCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) N a (denominatorCusp c.val) =
      etaCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) N b (denominatorCusp c.val)) :
    ∀ d ∈ N.divisors, a d = b d := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (etaCuspOrderMatrix_det_ne_zero N hN))
  intro d hd
  have eqn : (etaCuspOrderMatrix N) *ᵥ (fun d ↦ (a d.val : ℚ)) =
      (etaCuspOrderMatrix N) *ᵥ (fun d ↦ (b d.val : ℚ)) := by
    funext c
    have he := h c
    rw [← integralCuspOrders_mulVec, ← integralCuspOrders_mulVec] at he
    simp only [Matrix.mulVec, dotProduct, integralCuspOrders] at he
    simp only [Matrix.mulVec, dotProduct, etaCuspOrderMatrix_entry]
    exact_mod_cast he
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu eqn
  exact_mod_cast congrFun hinj ⟨d, hd⟩

/-- For cusp multiplicities w with a common nonzero degree for the dilated
discriminants, every degree-zero order vector is realized, up to a uniform
positive multiple, by the actual meromorphic germs of a weight-zero eta quotient. -/
theorem exists_etaProduct_of_degree_zero_orders (N : ℕ) (hN : 0 < N)
    (w : LevelDivisors N → ℤ) (k : ℤ) (hk : k ≠ 0)
    (degree : ∀ d, ∑ c, w c * integralCuspOrders N c d = k) :
    ∃ m : ℤ, 0 < m ∧ ∀ y : LevelDivisors N → ℤ, (∑ c, w c * y c) = 0 →
      ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ ∀ c : LevelDivisors N,
        let g := denominatorCusp c.val
        let W := gammaZeroCuspWidth N g
        let F := UpperHalfPlane.cuspFunction W
          (fun z : UpperHalfPlane ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = (m*y c : ℤ) := by
  obtain ⟨m, hm, all⟩ := exists_multiple_cuspOrders N hN
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  obtain ⟨b, hb⟩ := all y
  have hsum : (∑ d, b d) = 0 := by
    apply eq_zero_of_ne_zero_of_mul_right_eq_zero hk
    calc
      (∑ d, b d)*k = ∑ d, ∑ c, w c * (integralCuspOrders N c d * b d) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        rw [← degree d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ c, w c * ((integralCuspOrders N) *ᵥ b) c := by
        rw [Finset.sum_comm]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      _ = m*(∑ c, w c*y c) := by
        rw [hb, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by change w c * (m * y c) = _; ring
      _ = 0 := by rw [hy, mul_zero]
  let a (n : ℕ) : ℤ := if hn : n ∈ N.divisors then b ⟨n, hn⟩ else 0
  have ha (d : LevelDivisors N) : a d.val = b d := by simp only [a, dite_eq_left d.property]
  have weight : ∑ d ∈ N.divisors, a d = 0 := by
    rw [← Finset.sum_coe_sort N.divisors a]
    simpa only [ha] using hsum
  refine ⟨a, weight, fun c ↦ ?_⟩
  have heq : etaCuspOrder (gammaZeroCuspWidth N (denominatorCusp c.val)) N a
      (denominatorCusp c.val) = m*y c := by
    rw [← integralCuspOrders_mulVec]
    simpa only [ha, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] using congrFun hb c
  have h := etaProduct_order_at_gammaZero_cusp N hN (denominatorCusp c.val) a weight
  exact ⟨h.1, h.2.trans (congrArg _ heq)⟩

end OggCES.J0
