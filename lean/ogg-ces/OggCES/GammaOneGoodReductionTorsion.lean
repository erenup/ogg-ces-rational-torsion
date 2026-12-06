import OggCES.GammaOneDiamondOrders
import Theorems.Thm_ModularCurve_frobeniusQuadratic_tateModule_jOne
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure

/-! # Prime-to-residue-characteristic torsion and good reduction of J₁(N) -/

noncomputable section
namespace OggCES.J1.GoodReduction

open ModularCurve CongruenceSubgroup OggCES.J1.Cuspidal
open P2MW.S_ModularCurve_frobeniusQuadratic_tateModule_jOne.ModularCurve.A2JOneFrobQuad

variable {N r : ℕ} [NeZero N] [Fact r.Prime]

/-- Reduction on the Fourier model of J₁(N) is injective on geometric m-torsion
at every good prime r prime to m. -/
theorem reduction_injective (good : ¬ r ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ))
    (lies : A.LiesOverPrime r) {m : ℕ} (away : ¬ r ∣ m) (x y : JOne N)
    (hx : m • x = 0) (hy : m • y = 0)
    (red : reductionQExpModL A (Gamma1 N) x = reductionQExpModL A (Gamma1 N) y) : x = y := by
  apply sub_eq_zero.mp
  apply D4_gamma1 N A good lies (D1_gamma1 N A good lies).2 m away (x-y)
  · rw [nsmul_sub,hx,hy,sub_self]
  · let rho : JOne N →+ _ := reductionQExpModL A (Gamma1 N)
    exact (rho.map_sub x y).trans (sub_eq_zero.mpr red)

/-- An integer unit at level N specifies the same map on geometric divisor
classes as the lower-right matrix convention of the manuscript. -/
theorem jacobian_diamond (a : ℕ) (good : a.Coprime N) (x : JOne N) :
    Diamond.pointAction N (ZMod.unitOfCoprime a good) • x = diamondOneBar N a x := by
  let d := ZMod.unitOfCoprime a good
  have eqn : (d.val.val : ZMod N) = (a : ZMod N) := by
    rw [ZMod.natCast_zmod_val,ZMod.coe_unitOfCoprime]
  have eqBar := (diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar N).2.2.2.2.1
    d.val.val a (ZMod.val_coe_unit_coprime d) good eqn
  rw [Diamond.on_jacobian,diamondOneBar_apply,diamondOneBar_apply]
  exact congrArg (fun e : x1FunctionFieldBar N ≃ₐ[AlgebraicClosure ℚ] x1FunctionFieldBar N ↦
    AlgebraicCurve.SemilinearAut.ofAlgAut e • x) eqBar

/-- Eichler–Shimura on a rational torsion point in the manuscript's convention.
The torsion order can be any positive integer prime to the good residue characteristic. -/
theorem hecke_on_rational_torsion (good : r.Coprime N) (x : rationalJOne N) {m : ℕ}
    (away : ¬ r ∣ m) (killed : m • x.val = 0) :
    heckeOperatorOneBar N ⟨r,Fact.out⟩ x.val =
      Diamond.pointAction N (ZMod.unitOfCoprime r good) • x.val + r • x.val := by
  have prime := (Fact.out : r.Prime)
  obtain ⟨A,σ,lies,frob⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨r,prime⟩
  have h := torsion_key N prime A lies (prime.coprime_iff_not_dvd.mp good) σ frob x.val m away killed
  simp only [x.property σ] at h
  rw [jacobian_diamond]
  apply sub_eq_zero.mp
  calc
    _ = -(diamondOneBar N r x.val - heckeOperatorOneBar N ⟨r,prime⟩ x.val + r • x.val) := by abel
    _ = 0 := by rw [h,neg_zero]

theorem hecke_on_primary_of_ne (good : r.Coprime N) {ℓ : ℕ} (prime : ℓ.Prime)
    (different : r ≠ ℓ) (x : rationalJOne N) (primary : x ∈ AddCommGroup.primaryComponent (rationalJOne N) ℓ) :
    heckeOperatorOneBar N ⟨r,Fact.out⟩ x.val =
      Diamond.pointAction N (ZMod.unitOfCoprime r good) • x.val + r • x.val := by
  obtain ⟨k,hk⟩ := primary
  apply hecke_on_rational_torsion good x (m := ℓ^k)
  · intro h
    exact different ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) prime).mp
      ((Fact.out : r.Prime).dvd_of_dvd_pow h))
  · exact congrArg Subtype.val hk

end OggCES.J1.GoodReduction

