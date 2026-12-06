import OggCES.GammaOneRationalPrimaryReduction
import OggCES.GammaOneHeckeTheta

/-! # The Hecke relation on all rational torsion at a good odd prime -/

noncomputable section
namespace OggCES.J1.GoodReduction

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation

variable {N r : ℕ} [NeZero N] [Fact r.Prime]

/-- The odd-primary and prime-to-r specialization results together determine
Tᵣ on every rational torsion point for an odd good prime r. -/
theorem hecke_on_torsion_of_odd_residue (good : r.Coprime N) (odd : 2 < r)
    (x : rationalJOne N) (finite : IsOfFinAddOrder x.val) :
    heckeOperatorOneBar N ⟨r,Fact.out⟩ x.val =
      Diamond.pointAction N (ZMod.unitOfCoprime r good) • x.val + r • x.val := by
  have rp := (Fact.out : r.Prime)
  obtain ⟨k,m,away,ord⟩ := Nat.exists_eq_pow_mul_and_not_dvd (addOrderOf_pos_iff.mpr finite).ne' r rp.ne_one
  let T := heckeOperatorOneBar N (⟨r,rp⟩ : Nat.Primes)
  let D := diamondOneBar N r
  let H : JOne N →+ JOne N := T - D - r • AddMonoidHom.id (JOne N)
  have evaluate (y : JOne N) : H y = T y - D y - r • y := rfl
  have kill : (r^k*m) • x.val = 0 := ord ▸ addOrderOf_nsmul_eq_zero x.val
  have dvdM : m • H x.val = 0 := by
    have e := hecke_on_rational_odd_primary good rp odd (m • x) ⟨k,(mul_smul _ _ _).symm.trans kill⟩
    rw [jacobian_diamond] at e
    rw [← map_nsmul,evaluate]
    change T (m • x.val) = D (m • x.val) + r • (m • x.val) at e
    rw [e]; abel
  have dvdR : r^k • H x.val = 0 := by
    have z : m • (r^k • x.val) = 0 := by rw [← mul_smul,Nat.mul_comm,kill]
    have e := hecke_on_rational_torsion good (r^k • x) away z
    rw [jacobian_diamond] at e
    rw [← map_nsmul,evaluate]
    change T (r^k • x.val) = D (r^k • x.val) + r • (r^k • x.val) at e
    rw [e]; abel
  have gcd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr dvdR)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr dvdM)
  have cop := (rp.coprime_iff_not_dvd.mpr away).pow_left k
  rw [cop.gcd_eq_one] at gcd
  have hz := AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gcd)
  rw [evaluate] at hz
  rw [jacobian_diamond]
  change T x.val = D x.val + r • x.val
  calc
    _ = (T x.val - D x.val - r • x.val) + (D x.val + r • x.val) := by abel
    _ = _ := by rw [hz,zero_add]

/-- Θᵣ kills the class of each invariant degree-zero divisor with torsion
class, without a restriction on the order, whenever r is good and odd. -/
theorem class_theta_of_odd_residue (good : r.Coprime N) (odd : 2 < r) (B : GeometricDegreeZero N)
    (fixed : ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • B.val = B.val)
    (finite : IsOfFinAddOrder (Pic0.mk B)) : Pic0.mk (thetaDegreeZero good B) = 0 := by
  let t := Diamond.pointAction N (ZMod.unitOfCoprime r good)
  let P := Pic0.mk B
  have rat (σ : GaloisGroup) : arithmeticGalois (x1FunctionField N) σ • P = P := by
    rw [show P = Pic0.mk B from rfl,SemilinearAut.pic0_smul_mk]
    exact congrArg Pic0.mk (Subtype.ext (fixed σ))
  let Q : rationalJOne N := ⟨t⁻¹ • P,fun σ ↦ by
    change arithmeticGalois (x1FunctionField N) σ • (t⁻¹ • P) = t⁻¹ • P
    rw [← mul_smul,(Diamond.galois_commutes N σ _).inv_right.eq,mul_smul,rat]⟩
  have torsion : IsOfFinAddOrder Q.val := (DistribSMul.toAddMonoidHom (JOne N) t⁻¹).isOfFinAddOrder finite
  have e := hecke_on_torsion_of_odd_residue good odd Q torsion
  change heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P) = t • (t⁻¹ • P) + r • (t⁻¹ • P) at e
  rw [smul_inv_smul] at e
  rw [class_theta]
  change heckeOperatorOneBar N ⟨r,Fact.out⟩ (t⁻¹ • P) - P - r • (t⁻¹ • P) = 0
  rw [e]
  abel

end OggCES.J1.GoodReduction

