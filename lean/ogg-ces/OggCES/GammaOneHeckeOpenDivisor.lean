import OggCES.GammaOneGeometricHeckeNorm
import OggCES.GammaOneHeckeQuotient
import OggCES.GammaOneOpenUnitPullback

/-! # The good Hecke correspondence on the complement of the cusps -/

noncomputable section
namespace OggCES.J1.GoodHecke

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal OggCES.J1.HeckeRelation
open P2MW.S_ModularCurve_ord_heckeAlphaC_jGeomGen_neg_iff_ord_heckeBetaC_jGeomGen_neg.CuspsLegsE4

local notation "C" => AlgebraicClosure ℚ
variable {N r : ℕ} [NeZero N] [Fact r.Prime]
local notation "E" => x1FunctionFieldBar N
local notation "α" => heckeAlphaOneBar C N r
local notation "β" => heckeBetaOneBar C N r

/-- A point on the intermediate correspondence above a noncusp along α is
also above a noncusp along β. The modular equation is monic in j(rz). -/
theorem mixed_open (w : Place C (mixedField N r)) (ha : (heckeAlphaOneBar C N r).toRingHom.IsIntegral)
    (hb : (heckeBetaOneBar C N r).toRingHom.IsIntegral)
    (reg : 0 ≤ (w.restrictAlong α ha).ord (geometricJ N)) :
    0 ≤ (w.restrictAlong β hb).ord (geometricJ N) := by
  let j := α (geometricJ N)
  let jp := β (geometricJ N)
  obtain ⟨data,_⟩ := exists_modularPolynomialData_evalSymm r
  have integral : IsIntegral (Algebra.adjoin C ({j} : Set ↥(mixedField N r))) jp := by
    apply isIntegral_adjoin_of_eval₂_eq_zero C _ data.Φ data.monic
    change data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (jqModC C)).toRingHom jp.val = 0
    have eqn : jp.val = jqNModC C r := coe_heckeBetaOneBar N r (Dilation.prime_beta_defined N r) (geometricJ N)
    rw [eqn]
    exact eval₂_aeval_jqModC_jqNModC_eq_zero C r data
  have regJ : 0 ≤ w.ord j := by
    rw [show j = _ from rfl,w.ord_restrictAlong α ha]
    exact mul_nonneg (Int.natCast_nonneg _) reg
  have regB := w.ord_nonneg_of_mem (w.mem_toValuationSubring_of_isIntegral_adjoin
    (w.mem_toValuationSubring_of_ord_nonneg_alt ((map_ne_zero α).mpr (geometricJ_ne_zero N)) regJ) integral)
  change 0 ≤ w.ord (β (geometricJ N)) at regB
  rw [w.ord_restrictAlong β hb] at regB
  have positive : 0 < w.ramificationIndexAlong β := by
    let := algebraAlong β
    let := isScalarTower_along β
    let := isIntegral_along β hb
    exact w.ramificationIndex_pos
  exact nonneg_of_mul_nonneg_right regB (by exact_mod_cast positive)

/-- At each open point the Hecke correspondence preserves divisibility of
divisor coefficients, with all pullback ramification indices and pushforward
residue degrees included. Taking m=0 also shows that cusp support is preserved. -/
theorem onGeometricDivisors_open (m : ℤ) (D : Divisor C E)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → m ∣ D v)
    (v : GeometricPlace N) (hv : 0 ≤ v.ord (geometricJ N)) :
    m ∣ onGeometricDivisors N r D v := by
  classical
  have h : HeckeInputsOneAlong C N r := (heckeDiamondInputsAll N).1 ⟨r,Fact.out⟩
  have ha : (heckeAlphaOneBar C N r).toRingHom.IsIntegral := h.2.1
  have hb : (heckeBetaOneBar C N r).toRingHom.IsIntegral := h.2.2.1
  let : HasPrincipalDivisors C ↥(mixedField N r) := h.2.2.2.1
  let B := Divisor.pullbackAlong β hb D
  have mulOrd (w : Place C (mixedField N r)) (above : w.restrictAlong α ha = v) : m ∣ B w := by
    have eqn : B w = (w.ramificationIndexAlong β : ℤ)*D (w.restrictAlong β hb) :=
      Divisor.pullbackAlong_apply β hb D w
    rw [eqn]
    exact dvd_mul_of_dvd_right (orders _ (mixed_open w ha hb (above ▸ hv))) _
  let := algebraAlong α
  let := isScalarTower_along α
  let := isIntegral_along α ha
  change m ∣ Divisor.pushforward (↥E) B v
  rw [Divisor.pushforward_apply]
  apply Finset.dvd_sum
  intro w _
  split_ifs with above
  · exact dvd_mul_of_dvd_left (mulOrd w above) _
  · exact dvd_zero _

/-- Lemma hecke1(d) for open divisors on the actual geometric X₁(N). -/
theorem onFunctions_open_orders (good : r.Coprime N) (m : ℤ) (f : (x1FunctionField N)ˣ)
    (orders : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      m ∣ v.ord (rationalFunctionHom (x1FunctionField N) f.val))
    (v : GeometricPlace N) (hv : 0 ≤ v.ord (geometricJ N)) :
    m ∣ v.ord (rationalFunctionHom (x1FunctionField N) (onFunctions good f.val)) := by
  let d := ZMod.unitOfCoprime r good
  obtain ⟨B,_,_,ord⟩ := exists_invariant_principal N f.ne_zero
  rw [← onFunctions_divisor good f.ne_zero B.val ord]
  apply onGeometricDivisors_open m _ _ v hv
  intro w hw
  rw [SemilinearAut.divisor_smul_apply,inv_inv,ord]
  exact orders _ ((Diamond.order_j N d w).symm ▸ hw)

end OggCES.J1.GoodHecke

