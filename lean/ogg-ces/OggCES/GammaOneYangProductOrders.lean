import OggCES.GammaOneYangIndependence
import OggCES.GammaOneYangComplementOrder

/-! # Geometric orders of all rational Yang products on the Fricke orbit -/

noncomputable section
namespace OggCES.J1.Yang

open AlgebraicCurve ModularCurve UpperHalfPlane CongruenceSubgroup OggCES.J1.Cuspidal
open OggCES.J0 OggCES.J0.CongruenceFourier OggCES.J0.ComplexFourier OggCES.J0.TraceCongruence Filter
open scoped Topology

variable {N : ℕ} [NeZero N]
local notation "I" => {a : ℕ // a ∈ indices N}

/-- Clear the negative exponents to obtain a product identity in the rational
function field, valid before evaluating it at a geometric place. -/
theorem yang_power_product (odd : Odd N) (m : ℕ → ℤ) (h : YangLattice N m) :
    rationalFunction N odd m h ^ (12*N) * (∏ a : I, basisUnit odd a ^ (-(m a)).toNat) =
      ∏ a : I, basisUnit odd a ^ (m a).toNat := by
  classical
  let z : ℍ := ⟨Complex.I,by simp⟩
  let j := (slashFixed (Gamma1 N)).subtype.comp (Fourier.towerEmbedding N)
  let φ := (DiscCenter.germs (z:ℂ)).subtype.comp ((interiorGerm z).comp j)
  let A := Germ.coeRingHom (𝓝[≠] (z:ℂ)) (R := ℂ)
  have values (e : ℕ → ℤ) (mem : YangLattice N e) :
      φ (rationalFunction N odd e mem).val = A (product N (NeZero.pos N) e ∘ ofComplex) := by
    change (DiscCenter.germs (z:ℂ)).subtype (interiorGerm z (j _)) = _
    rw [show j (rationalFunction N odd e mem).val = (generator N odd e mem).value from
      towerEmbedding_rationalFunction N odd e mem,interiorGerm_generator]
    rfl
  let v (a : I) := product N (NeZero.pos N) (singlePower N a.val) ∘ ofComplex
  have basis (a : I) : φ (basisUnit odd a).val = A (v a) := values _ _
  apply Units.ext
  apply (interiorGerm z).injective.comp j.injective
  apply Subtype.ext
  change φ ((rationalFunction N odd m h ^ (12*N) * ∏ a : I, basisUnit odd a ^ (-(m a)).toNat).val) =
    φ ((∏ a : I, basisUnit odd a ^ (m a).toNat).val)
  simp only [Units.val_mul,Units.val_pow_eq_pow_val,Units.coe_prod,map_mul,map_pow,map_prod,values,basis]
  simp only [← map_pow A,← map_prod A,← map_mul A]
  apply congrArg A
  funext q
  let x := ofComplex q
  let f (a : I) := factor N (NeZero.pos N) a.val x
  have single (a : I) : v a q = f a ^ (12*N) := singlePower_product a.property x
  have expand : product N (NeZero.pos N) m x = ∏ a : I, f a ^ m a :=
    (Finset.prod_coe_sort (f := fun i ↦ factor N (NeZero.pos N) i x ^ m i) (s := indices N)).symm
  simp only [Pi.mul_apply,Pi.pow_apply,Finset.prod_apply]
  change product N (NeZero.pos N) m x ^ (12*N) * (∏ a : I, v a q ^ (-(m a)).toNat) =
    ∏ a : I, v a q ^ (m a).toNat
  rw [expand,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  have bounds := Finset.mem_Icc.mp a.property
  have nz : f a ≠ 0 := factor_ne_zero (NeZero.pos N) bounds.1 (by omega) x
  have ex : m a + ((-(m a)).toNat : ℤ) = ((m a).toNat : ℤ) := by omega
  have commutePow (k : ℕ) : (f a ^ (12*N))^k = (f a ^ k)^(12*N) := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [single,commutePow (-(m a)).toNat,commutePow (m a).toNat,← mul_pow]
  apply congrArg (· ^ (12*N))
  rw [← zpow_natCast,← zpow_add₀ nz,ex,zpow_natCast]

/-- In the local parameter at every nonrational cusp, the geometric order of
the unit with exponent vector m is the sum of m divided by twelve. -/
theorem yang_cyclotomic_order {p : ℕ} [Fact p.Prime] (large : 5 ≤ p) (odd : Odd p) (m : ℕ → ℤ)
    (h : YangLattice p m) (d : (ZMod p)ˣ) :
    12 * (primeCyclotomicCusp p d).ord (rationalFunctionHom (x1FunctionField p)
      (rationalFunction p odd m h).val) = total p m := by
  classical
  let v := primeCyclotomicCusp p d
  let ord := geometricOrderHom v
  have e := congrArg (fun u ↦ ord (Additive.ofMul u)) (yang_power_product odd m h)
  simp only [ofMul_mul,ofMul_pow,ofMul_prod,map_add,map_nsmul,map_sum,nsmul_eq_mul] at e
  have vals (a : ↥(indices p)) : ord (.ofMul (basisUnit odd a)) = p :=
    single_yang_cyclotomic_order large odd a.val a.property d
  simp only [vals] at e
  let x := ord (.ofMul (rationalFunction p odd m h))
  have diff : (∑ a : ↥(indices p), ((m a).toNat : ℤ) * p) -
      ∑ a : ↥(indices p), ((-(m a)).toNat : ℤ) * p = total p m * p := by
    rw [← Finset.sum_sub_distrib]
    change _ = (∑ a ∈ indices p, 1*m a) * p
    rw [← Finset.sum_coe_sort (f := fun i ↦ 1*m i) (s := indices p),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [← sub_mul,one_mul]
    exact congrArg (· * (p:ℤ)) (by omega)
  change 12*x = total p m
  apply (mul_left_inj' (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mp
  change ((12*p:ℕ):ℤ)*x + _ = _ at e
  push_cast at e
  linear_combination e + diff

end OggCES.J1.Yang

