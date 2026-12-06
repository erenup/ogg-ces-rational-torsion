import OggCES.GammaOneYangGeometricOrders

/-! # The fractional order of an individual Yang factor at a geometric cusp -/

noncomputable section
namespace OggCES.J1.Yang

open ModularCurve OggCES.J0 OggCES.J1.Cuspidal
open scoped MatrixGroups

private theorem bernoulliNumerator_div (d : ℕ) (dp : 0 < d) (z : ℤ) :
    (bernoulliNumerator d (z % (d:ℤ)).toNat : ℚ) / (12*d) =
      (d:ℚ)/2 * ((Int.fract ((z:ℚ)/d))^2 - Int.fract ((z:ℚ)/d) + 1/6) := by
  have positive : (0:ℤ) < d := by exact_mod_cast dp
  have dn : (d:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have e : (((z % (d:ℤ)).toNat : ℕ):ℚ) = ((z % (d:ℤ):ℤ):ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg z positive.ne')
  rw [Int.fract_div_intCast_eq_div_intCast_mod]
  unfold bernoulliNumerator
  push_cast
  rw [e]
  field_simp [dn]
  ring

/-- Equation (pporder) of the manuscript. The fractional order of Eᵢ is the
geometric order of the descended function Eᵢ^(12N) divided by 12N. -/
theorem yang_factor_order_bernoulli {N : ℕ} [NeZero N] (large : 5 ≤ N) (odd : Odd N)
    (i : {a : ℕ // a ∈ indices N}) (g : SL(2,ℤ)) :
    let d := N.gcd (g 1 0).natAbs
    let t := Int.fract ((((i.val:ℤ)*g 0 0:ℤ):ℚ)/d)
    (((fourierCuspPlace N g).ord (rationalFunctionHom (x1FunctionField N)
      (basisUnit odd i).val) : ℤ):ℚ)/(12*N) = (d:ℚ)/2 * (t^2-t+1/6) := by
  let d := N.gcd (g 1 0).natAbs
  let z := (i.val:ℤ)*g 0 0
  let b := bernoulliNumerator d (z % (d:ℤ)).toNat
  let o := (fourierCuspPlace N g).ord (rationalFunctionHom (x1FunctionField N) (basisUnit odd i).val)
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
  have qd : (d:ℚ) ≠ 0 := by exact_mod_cast dp.ne'
  have qn : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := yang_order_at_fourier_cusp large odd (singlePower N i.val) (singlePower_lattice i.property) g
  change 12*(d:ℤ)*o = cuspNumerator N d (g 0 0) (singlePower N i.val) at h
  have sum : cuspNumerator N d (g 0 0) (singlePower N i.val) = b * (12*(N:ℤ)) := by
    simp [cuspNumerator,singlePower,mul_ite,i.property,b,z]
  rw [sum] at h
  have hq : 12*(d:ℚ)*(o:ℚ) = (b:ℚ)*(12*(N:ℚ)) := by exact_mod_cast h
  calc
    (o:ℚ)/(12*N) = (b:ℚ)/(12*d) := (div_eq_div_iff (mul_ne_zero (by norm_num) qn) (mul_ne_zero (by norm_num) qd)).mpr (by linear_combination hq)
    _ = _ := bernoulliNumerator_div d dp z

end OggCES.J1.Yang

