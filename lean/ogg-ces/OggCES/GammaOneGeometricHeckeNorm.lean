import OggCES.GammaOneGeometricHeckeBranches
import OggCES.HeckeNormBranches
import Theorems.Thm_ModularCurve_heckeDiamondInputsAll

/-! # The field norm and the divisor correspondence for the multiplicative Hecke operator -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open OggCES.J1.Cuspidal

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "α" => heckeAlphaOneBar C N r
local notation "β" => heckeBetaOneBar C N r
local notation "ι" => rationalFunctionHom (x1FunctionField N)

private theorem inputs (N r : ℕ) [NeZero N] [Fact r.Prime] : HeckeInputsOneAlong C N r :=
  (heckeDiamondInputsAll N).1 ⟨r,Fact.out⟩

private instance principal (N r : ℕ) [NeZero N] [Fact r.Prime] :
    HasPrincipalDivisors C ↥(mixedField N r) := (inputs N r).2.2.2.1

/-- Field norm along the geometric forgetful map from the intermediate curve. -/
def geometricNorm (x : mixedField N r) : E :=
  letI := algebraAlong α
  Algebra.norm (↥E) x

/-- The r+1 explicit embeddings exhaust the conjugates over the geometric
function field, including for an arbitrary element of the intermediate field. -/
theorem geometricNorm_product (good : r.Coprime N) (x : mixedField N r) :
    (geometricEmbedding N (geometricNorm x)).val = ∏ i : Option (ZMod r), geometricBranch good i x := by
  let := algebraAlong α
  let : Module.Finite (↥E) ↥(mixedField N r) := (inputs N r).2.2.2.2.1
  apply HeckeBranches.norm_product _ (geometricBranch good) (geometricBranch_alpha good)
    (geometricBranch_injective good) _ x
  rw [Fintype.card_option,ZMod.card]
  change r+1 = finrankAlong C α
  rw [finrankAlong_heckeAlphaOneBar,if_neg ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good)]

/-- On the actual geometric curve, the analytic Hecke product is the norm
along α of β applied to the diamond pullback of f. -/
theorem onFunctions_norm (good : r.Coprime N) (f : x1FunctionField N) :
    ι (onFunctions good f) =
      geometricNorm (β (ι (Diamond.pullback N (ZMod.unitOfCoprime r good) f))) := by
  apply (geometricEmbedding N).injective
  apply Subtype.ext
  rw [geometricEmbedding_rational,geometricNorm_product good,tower_onFunctions_cosets]
  exact Finset.prod_congr rfl fun i _ ↦ (geometricBranch_beta good i _).symm

/-- Pull back by β and push forward by α, in the same orientation as the
FLT endomorphism of J₁(N). -/
def onGeometricDivisors (N r : ℕ) [NeZero N] [Fact r.Prime] : Divisor C (x1FunctionFieldBar N) →+
    Divisor C (x1FunctionFieldBar N) :=
  heckeDivOneBar (inputs N r).2.1 (inputs N r).2.2.1

theorem degree_onGeometricDivisors (good : r.Coprime N) (D : Divisor C E) :
    Divisor.degree (onGeometricDivisors N r D) = (r+1 : ℕ) * Divisor.degree D := by
  calc
    _ = (finrankAlong C β : ℤ) * Divisor.degree D := Divisor.degree_correspondence β α
      (inputs N r).2.2.1 (inputs N r).2.1 (inputs N r).2.2.2.2.2.1 D
    _ = _ := by rw [finrankAlong_heckeBetaOneBar C N r (inputs N r).1,
      if_neg ((Fact.out : r.Prime).coprime_iff_not_dvd.mp good)]

/-- Divisor form of the norm identity at every geometric place, including cusps.
The input divisor is transported by the inverse diamond action. -/
theorem onFunctions_divisor (good : r.Coprime N) {f : x1FunctionField N} (hf : f ≠ 0)
    (D : Divisor C E) (ord : ∀ v : GeometricPlace N, D v = v.ord (ι f)) (v : GeometricPlace N) :
    onGeometricDivisors N r ((Diamond.pointAction N (ZMod.unitOfCoprime r good))⁻¹ • D) v =
      v.ord (ι (onFunctions good f)) := by
  let d := ZMod.unitOfCoprime r good
  let g := ι (Diamond.pullback N d f)
  let B := (Diamond.pointAction N d)⁻¹ • D
  have orderB (w : GeometricPlace N) : B w = w.ord g := by
    rw [show B = _ from rfl,SemilinearAut.divisor_smul_apply,inv_inv,ord,Diamond.order_pullback]
  have βi : (heckeBetaOneBar C N r).toRingHom.IsIntegral := (inputs N r).2.2.1
  have orderPull (w : Place C (mixedField N r)) :
      Divisor.pullbackAlong β βi B w = w.ord (β g) := by
    exact (Divisor.pullbackAlong_apply β βi B w).trans ((congrArg
      (fun z : ℤ ↦ (w.ramificationIndexAlong β : ℤ)*z) (orderB _)).trans (w.ord_restrictAlong β βi g).symm)
  have ng : β g ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero ι).mpr
    ((map_ne_zero (Diamond.pullback N d)).mpr hf))
  rw [onFunctions_norm good]
  exact (inputs N r).2.2.2.2.2.2 (β g) ng (Divisor.pullbackAlong β βi B) orderPull v

/-- Computing the geometric correspondence on a divisor and taking its class
recovers the original Hecke action on the Jacobian. -/
theorem class_onGeometricDivisors (good : r.Coprime N) (D : GeometricDegreeZero N) :
    let B : GeometricDegreeZero N := ⟨onGeometricDivisors N r D.val,by
      rw [Divisor.mem_degZero,degree_onGeometricDivisors good,Divisor.mem_degZero.mp D.property,mul_zero]⟩
    Pic0.mk B = heckeOperatorOneBar N ⟨r,Fact.out⟩ (Pic0.mk D) := by
  change _ = heckeOperatorOneAlong C N r (Pic0.mk D)
  rw [heckeOperatorOneAlong_eq (inputs N r).1 (inputs N r).2.1
    (inputs N r).2.2.1 (inputs N r).2.2.2.2.2.1 (inputs N r).2.2.2.2.1 (inputs N r).2.2.2.2.2.2]
  rfl

end OggCES.J1.GoodHecke

