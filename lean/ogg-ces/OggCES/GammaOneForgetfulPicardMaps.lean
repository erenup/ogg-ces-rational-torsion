import OggCES.GammaOneForgetfulDegree
import OggCES.UpstreamHeckeInputs

/-! # Pullback and norm on the Jacobians of the forgetful cover -/

noncomputable section
namespace OggCES.J1.Forgetful

open AlgebraicCurve ModularCurve OggCES.J0.UpstreamModular
open scoped MatrixGroups
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "φ" => forgetfulMap N
local notation "integ" => forgetful_integral N
private theorem cover_finite : FiniteAlong C φ := (finite_and_degree_dvd N).1
local notation "fin" => cover_finite N
local notation "sep" => forgetful_separable N

local instance : HasPrincipalDivisors C ↥(x1FunctionFieldBar N) :=
  (isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C N).toHasPrincipalDivisors
local instance : HasPrincipalDivisors C ↥(modularFunctionFieldBar N) :=
  fullPrincipal C N

private theorem fund : FundamentalIdentityAlong C φ integ := fundamentalIdentityAlong φ integ fin sep
private theorem normLaw : NormFormulaAlong C φ fin := normFormulaAlong φ fin sep

private def pullGeom : JZero N →+ JOne N := Pic0.pullbackAlongHom φ integ (fund N)

private theorem pullGeom_equivariant (σ : Cuspidal.GaloisGroup) (z : JZero N) :
    pullGeom N (σ • z) = σ • pullGeom N z :=
  P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.ModularCurve.pullbackAlongHom_galois_smul
    (modularFunctionFieldFull N) (x1FunctionField N) φ (coe_inclusionBar C (field_inclusion N)) integ (fund N) σ z

private theorem pullGeom_fixed (x : rationalJZero N) : pullGeom N x.val ∈ Cuspidal.rationalJOne N :=
  fun σ ↦ (pullGeom_equivariant N σ x.val).symm.trans (congrArg (pullGeom N) (x.property σ))

/-- Pullback of a rational Jacobian point along the map forgetting the generator. -/
def pull : rationalJZero N →+ Cuspidal.rationalJOne N where
  toFun x := ⟨pullGeom N x.val,pullGeom_fixed N x⟩
  map_zero' := Subtype.ext (pullGeom N).map_zero
  map_add' x y := Subtype.ext ((pullGeom N).map_add x.val y.val)

/-- Pushforward on geometric divisor classes. -/
def push : JOne N →+ JZero N := Pic0.pushforwardAlongHom φ integ fin (normLaw N)

/-- The norm on classes is induced by pushforward of degree-zero divisors. -/
theorem push_mk (D : Divisor.degZero (K:=C) (F:=x1FunctionFieldBar N)) :
    push N (Pic0.mk D) = Pic0.mk (Pic0.pushforwardAlongDegZero φ integ D) :=
  Pic0.pushforwardAlongHom_mk φ integ fin (normLaw N) D

private theorem divisor_push_pull (D : Divisor C (modularFunctionFieldBar N)) :
    Divisor.pushforwardAlong φ integ (Divisor.pullbackAlong φ integ D) = (finrankAlong C φ : ℤ) • D := by
  have hf (w : Cuspidal.GeometricPlace N) : w.inertiaDegAlong φ integ = 1 :=
    inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC (L:=C) (CongruenceSubgroup.Gamma1 N)
      (P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.ModularCurve.T_mem_Gamma1 N) (x1FunctionField N) rfl φ integ w
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,smul_add]
  | single v n =>
    have h := Divisor.correspondence_single_eq_finrankAlong_smul φ φ integ integ fin sep v
      (fun w hw ↦ Place.mem_fiberAlong.mp hw) (fun w _ ↦ hf w) (fun w _ ↦ hf w) n
    rwa [Divisor.correspondence_apply] at h

/-- Pulling back and then taking the norm multiplies a point by the cover degree. -/
theorem push_pull (x : rationalJZero N) : push N (pull N x).val = finrankAlong C φ • x.val :=
  P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.K1Transfer.pushforwardAlongHom_pullbackAlongHom
    φ integ (fund N) fin (normLaw N) (divisor_push_pull N) x.val

end OggCES.J1.Forgetful
