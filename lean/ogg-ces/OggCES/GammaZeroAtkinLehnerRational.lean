import OggCES.GammaZeroAtkinLehnerFactors
import OggCES.OddTorsionInvolutionSigns
import OggCES.UpstreamCuspidalClasses
import Theorems.Thm_ModularCurve_arithmeticGalois_smul_geomAut

/-! # Atkin–Lehner sign decomposition on the actual rational Jacobian -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve UpstreamModular

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "E" => modularFunctionFieldBar N

private def baseChangeAction : (F₀ ≃ₐ[ℚ] F₀) →* SemilinearAut C E :=
  SemilinearAut.ofAlgAut.comp (geomAut C F₀)

def pointAction (p : exactPrimes N) : SemilinearAut C E := baseChangeAction N (fieldInvolution N p)

theorem pointAction_square (p : exactPrimes N) : pointAction N p * pointAction N p = 1 := by
  rw [pointAction, ← map_mul, fieldInvolution_square, map_one]

theorem pointAction_commute (p q : exactPrimes N) : Commute (pointAction N p) (pointAction N q) :=
  (fieldInvolution_commute N p q).map (baseChangeAction N)

omit [NeZero N] in
theorem arithmetic_commute (p : exactPrimes N) (σ : Gal(C/ℚ)) :
    Commute (arithmeticGalois F₀ σ) (pointAction N p) := by
  apply Subtype.ext
  apply Prod.ext
  · exact RingEquiv.ext (arithmeticGalois_smul_geomAut C F₀ σ (fieldInvolution N p))
  · rfl

/-- Atkin–Lehner acting on the Galois-fixed points of the geometric Jacobian. -/
def rationalOperator (p : exactPrimes N) : rationalJZero N →+ rationalJZero N where
  toFun x := ⟨pointAction N p • x.val, fun σ => by
    change arithmeticGalois F₀ σ • pointAction N p • x.val = pointAction N p • x.val
    rw [← mul_smul, (arithmetic_commute N p σ).eq, mul_smul]
    exact congrArg (fun y : JZero N => pointAction N p • y) (x.property σ)⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)

theorem rationalOperator_square (p : exactPrimes N) (x : rationalJZero N) :
    rationalOperator N p (rationalOperator N p x) = x := by
  apply Subtype.ext
  change pointAction N p • pointAction N p • x.val = x.val
  rw [← mul_smul, pointAction_square, one_smul]

theorem rationalOperator_commute (p q : exactPrimes N) (x : rationalJZero N) :
    rationalOperator N p (rationalOperator N q x) = rationalOperator N q (rationalOperator N p x) := by
  apply Subtype.ext
  change pointAction N p • pointAction N q • x.val = pointAction N q • pointAction N p • x.val
  rw [← mul_smul, (pointAction_commute N p q).eq, mul_smul]

/-- For any odd primary component, membership in a subgroup can be tested on
points with simultaneous Atkin–Lehner signs at all primes exactly dividing N. -/
theorem primary_le_iff_joint_signs (ℓ : ℕ) (odd : ℓ.Coprime 2) (H : AddSubgroup (rationalJZero N)) :
    AddCommGroup.primaryComponent (rationalJZero N) ℓ ≤ H ↔
      ∀ x ∈ AddCommGroup.primaryComponent (rationalJZero N) ℓ,
        (∀ p : exactPrimes N, rationalOperator N p x = x ∨ rationalOperator N p x = -x) → x ∈ H := by
  constructor
  · exact fun all _ hx _ => all hx
  intro test x hx
  obtain ⟨k, hk⟩ := hx
  exact OggCES.mem_of_joint_involution_signs (rationalOperator N) (rationalOperator_square N)
    (rationalOperator_commute N) H (odd.pow_left k) Finset.univ
    (fun y hy signs => test y ⟨k, hy⟩ (fun p => signs p (Finset.mem_univ p))) x hk

end OggCES.J0.AtkinLehnerSigns

