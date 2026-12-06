import OggCES.GammaOneDiamondPullback
import OggCES.GammaOneRationalRepresentatives
import Theorems.Thm_ModularCurve_algEquiv_apply_eq_self_of_coe_mem_laurentBaseChange_qExpFunctionFieldC_gamma0_of_coe_eq_baseChangeAut_diamondAut
import Theorems.Thm_ModularCurve_arithmeticGalois_smul_geomAut

/-! # The diamond map on geometric places, principal divisors and rational cusps -/

noncomputable section
namespace OggCES.J1.Diamond

open ModularCurve AlgebraicCurve CongruenceSubgroup OggCES.J1.Cuspidal
open scoped MatrixGroups

variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "K" => x1FunctionField N
local notation "E" => x1FunctionFieldBar N
local notation "ι" => rationalFunctionHom K

/-- On points the diamond map is induced by the inverse field pullback. -/
def pointAction (d : (ZMod N)ˣ) : SemilinearAut C E :=
  SemilinearAut.ofAlgAut (geomAut C K (pullback N d⁻¹))

omit [NeZero N] in
theorem pointAction_eq_upstream (d : (ZMod N)ˣ) :
    pointAction N d = SemilinearAut.ofAlgAut (diamondAutBar N d.val.val) := by
  rw [P2MW.S_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar.DiamAutLaws.diamondAutBar_eq_geomAut]
  simp only [pointAction,pullback,inv_inv]

omit [NeZero N] in
theorem pointAction_rational (d : (ZMod N)ˣ) (f : K) :
    pointAction N d • ι f = ι (pullback N d⁻¹ f) :=
  geomAut_coeffEmb C K _ f

theorem pointAction_pullback (d : (ZMod N)ˣ) (f : K) :
    pointAction N d • ι (pullback N d f) = ι f := by
  rw [pointAction_rational,← pullback_mul,inv_mul_cancel,pullback_one]
  rfl

omit [NeZero N] in
/-- The map commutes with every arithmetic Galois automorphism, on the entire
geometric function field and hence on its places and divisor classes. -/
theorem galois_commutes (σ : GaloisGroup) (d : (ZMod N)ˣ) :
    Commute (arithmeticGalois K σ) (pointAction N d) := by
  apply Subtype.ext
  apply Prod.ext
  · apply RingEquiv.ext
    intro x
    exact arithmeticGalois_smul_geomAut C K σ _ x
  · rfl

theorem pointAction_j (d : (ZMod N)ˣ) : pointAction N d • geometricJ N = geometricJ N := by
  rw [pointAction_eq_upstream,SemilinearAut.ofAlgAut_smul]
  apply algEquiv_apply_eq_self_of_coe_mem_laurentBaseChange_qExpFunctionFieldC_gamma0_of_coe_eq_baseChangeAut_diamondAut
    N C (x1FunctionFieldBar N) rfl d.val.val (ZMod.val_coe_unit_coprime d)
    (diamondAutBar N d.val.val) (fun x x' eqn ↦ congrArg
      (fun z : x1FunctionFieldBar N ↦ ((diamondAutBar N d.val.val z : x1FunctionFieldBar N) : LaurentSeries C))
      (Subtype.ext eqn))
  change jqModC C ∈ laurentBaseChange C (qExpFunctionFieldC ℚ (Gamma0 N))
  rw [← map_jqModC (algebraMap ℚ C)]
  exact coeffEmb_mem_laurentBaseChange C
    (intFormRatiosC_subset ℚ (Gamma0 N) (jqModC_mem_intFormRatiosC ℚ (Gamma0 N)))

theorem order_j (d : (ZMod N)ˣ) (v : GeometricPlace N) :
    (pointAction N d • v).ord (geometricJ N) = v.ord (geometricJ N) := by
  simpa only [pointAction_j] using SemilinearAut.ord_smul (pointAction N d) v (geometricJ N)

/-- The order of a pulled-back function at v is the original order at the image of v. -/
theorem order_pullback (d : (ZMod N)ˣ) (f : K) (v : GeometricPlace N) :
    v.ord (ι (pullback N d f)) = (pointAction N d • v).ord (ι f) := by
  simpa only [pointAction_pullback] using
    (SemilinearAut.ord_smul (pointAction N d) v (ι (pullback N d f))).symm

/-- Pullback preserves the divisibility hypothesis of HN at every open place. -/
theorem pullback_open_orders (d : (ZMod N)ˣ) (m : ℤ) (f : K)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → m ∣ v.ord (ι f))
    (v : GeometricPlace N) (hv : 0 ≤ v.ord (geometricJ N)) :
    m ∣ v.ord (ι (pullback N d f)) := by
  rw [order_pullback]
  exact orders _ ((order_j N d v).symm ▸ hv)

/-- At all places, including the cusps, div(⟨d⟩f) is the inverse point action on div(f). -/
theorem principal_divisor_pullback (d : (ZMod N)ˣ) (f : K)
    (D D' : Divisor C E) (hD : ∀ v, D v = v.ord (ι f))
    (hD' : ∀ v, D' v = v.ord (ι (pullback N d f))) :
    D' = (pointAction N d)⁻¹ • D := by
  ext v
  rw [SemilinearAut.divisor_smul_apply,inv_inv,hD,hD',order_pullback]

/-- A rational cusp stays rational under every diamond map. -/
theorem rational_cusp_image (d : (ZMod N)ˣ) (v : GeometricPlace N)
    (pole : v.ord (geometricJ N) < 0) (fixed : ∀ σ : GaloisGroup, arithmeticGalois K σ • v = v) :
    (pointAction N d • v).ord (geometricJ N) < 0 ∧
      ∀ σ : GaloisGroup, arithmeticGalois K σ • (pointAction N d • v) = pointAction N d • v := by
  refine ⟨(order_j N d v).symm ▸ pole,fun σ ↦ ?_⟩
  rw [← mul_smul,(galois_commutes N σ d).eq,mul_smul,fixed]

omit [NeZero N] in
/-- On the actual Jacobian the direct diamond map is the library's diamond endomorphism. -/
theorem on_jacobian (d : (ZMod N)ˣ) (x : JOne N) :
    pointAction N d • x = diamondOneBar N d.val.val x := by
  rw [pointAction_eq_upstream,diamondOneBar_apply]

end OggCES.J1.Diamond

