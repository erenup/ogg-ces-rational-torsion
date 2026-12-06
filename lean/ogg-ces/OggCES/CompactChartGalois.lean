import OggCES.CompactPointOrders
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.FieldTheory.Galois.Infinite

/-! Galois conjugation of the height-one primes on both normalization charts,
with the actual order of every conjugate function. -/

section
noncomputable section
namespace OggCES.J0.CompactGalois
open IsDedekindDomain NormalizedCharts GlobalTate CompactWeil CompactChart FourierGalois
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false

section Abstract
variable (A B K E : Type) [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra B E] [IsFractionRing B E]
  [Algebra A B] [Algebra K E] [Algebra A E] [IsScalarTower A B E] [IsScalarTower A K E]
  [Algebra.IsAlgebraic K E] [Algebra.IsIntegral A B]

local instance integralClosure : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
def restricted (σ : Gal(E/K)) : B ≃ₐ[A] B := galRestrict A K E B σ

omit [IsDedekindDomain A] in
theorem restricted_value (σ : Gal(E/K)) (b : B) :
    algebraMap B E (restricted A B K E σ b) = σ (algebraMap B E b) :=
  algebraMap_galRestrict_apply A σ b

omit [IsDedekindDomain A] in
theorem restricted_valuation (σ : Gal(E/K)) (w : HeightOneSpectrum B) (x : E) :
    (HeightOneSpectrum.equivOfRingEquiv (restricted A B K E σ).toRingEquiv w).valuation E (σ x) =
      w.valuation E x := by
  let perm := HeightOneSpectrum.equivOfRingEquiv (restricted A B K E σ).toRingEquiv
  have reg (t : B) : (perm w).valuation E (σ (algebraMap B E t)) = w.valuation E (algebraMap B E t) := by
    rw [← restricted_value A B K E σ t,HeightOneSpectrum.valuation_of_algebraMap,HeightOneSpectrum.valuation_of_algebraMap]
    exact AlgebraicChartConjugacy.integral_order _ w t
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective B x
  simp only [map_div₀,reg,perm]
end Abstract

variable (s : Bool) (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N ≠ 0)
local notation "K" => field ℚ N hn
local notation "E" => field Constants N hn
local notation "F" => field k N hn
local instance : Algebra k F := (field k N hn).toSubalgebra.algebra
local notation "Base" => ring s ℚ N hn
local notation "Chart" => ring s Constants N hn
attribute [local instance] CompactChart.fieldAlgebra CompactChart.baseToField
theorem scalarChartTower : @IsScalarTower Base (ring s k N hn) F
    (baseAlgebra s k N hn).toSMul (inferInstance : Algebra (ring s k N hn) F).toSMul
    (baseToField s k N hn).toSMul :=
  @IsScalarTower.of_algebraMap_eq Base (ring s k N hn) F _ _ _ (baseAlgebra s k N hn) _
    (baseToField s k N hn) fun b ↦ (inclusion_field s k N hn b).symm
local instance : IsGalois K E := isGalois_constants N hn
local instance : Algebra.IsAlgebraic K E := (isGalois_constants N hn).to_normal.toIsAlgebraic

def chartEquiv (σ : Gal(E/K)) : Chart ≃ₐ[Base] Chart := by
  exact @restricted Base Chart K E _ _ (dedekind s Constants N hn) _ _
    _ (fraction s ℚ N hn) _ (fraction s Constants N hn) (baseAlgebra s Constants N hn)
    (fieldAlgebra Constants N hn) (baseToField s Constants N hn) (scalarChartTower s Constants N hn)
    (baseFractionTower s Constants N hn) (isGalois_constants N hn).to_normal.toIsAlgebraic
    (integral s Constants N hn) σ

def chartPerm (σ : Gal(E/K)) : Equiv.Perm (HeightOneSpectrum Chart) :=
  HeightOneSpectrum.equivOfRingEquiv (chartEquiv s N hn σ).toRingEquiv

theorem chartEquiv_value (σ : Gal(E/K)) (b : Chart) :
    (chartEquiv s N hn σ b).val = σ b.val := by
  exact @restricted_value Base Chart K E _ _ (dedekind s Constants N hn) _ _
    _ (fraction s ℚ N hn) _ (fraction s Constants N hn) (baseAlgebra s Constants N hn)
    (fieldAlgebra Constants N hn) (baseToField s Constants N hn) (scalarChartTower s Constants N hn)
    (baseFractionTower s Constants N hn) (isGalois_constants N hn).to_normal.toIsAlgebraic
    (integral s Constants N hn) σ b

theorem chart_valuation (σ : Gal(E/K)) (w : HeightOneSpectrum Chart) (x : E) :
    (chartPerm s N hn σ w).valuation E (σ x) = w.valuation E x := by
  exact @restricted_valuation Base Chart K E _ _ (dedekind s Constants N hn) _ _
    _ (fraction s ℚ N hn) _ (fraction s Constants N hn) (baseAlgebra s Constants N hn)
    (fieldAlgebra Constants N hn) (baseToField s Constants N hn) (scalarChartTower s Constants N hn)
    (baseFractionTower s Constants N hn) (isGalois_constants N hn).to_normal.toIsAlgebraic
    (integral s Constants N hn) σ w x

theorem chart_orders (σ : Gal(E/K)) (w : HeightOneSpectrum Chart) (u : Eˣ) :
    fourierPrincipal Constants N hn (Additive.ofMul (Units.map σ.toRingEquiv.toMonoidHom u)) (point s Constants N hn (chartPerm s N hn σ w)) =
      fourierPrincipal Constants N hn (Additive.ofMul u) (point s Constants N hn w) := by
  rw [principal_order,principal_order]
  exact congrArg (fun t ↦ -WithZero.log t) (chart_valuation s N hn σ w u.val)

end OggCES.J0.CompactGalois
