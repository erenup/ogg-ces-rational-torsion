import OggCES.DyadicEtaTwistTower
import OggCES.TowerInteriorGerms

/-! # Multiplication of the actual cubed eta products and their binary patterns -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open UpperHalfPlane ModularForm CongruenceFourier Filter Function
open scoped Topology

theorem etaTwist_add (N : ℕ) (a b : ℕ → ℤ) (z : ℍ) :
    etaTwist N (a+b) z = etaTwist N a z * etaTwist N b z := by
  change (∏ d ∈ N.divisors, eta ((d:ℂ)*z)^(3*(a d+b d))) = _ * _
  rw [← show (∏ d ∈ N.divisors, eta ((d:ℂ)*z)^(3*a d)) = etaTwist N a z from rfl,
    ← show (∏ d ∈ N.divisors, eta ((d:ℂ)*z)^(3*b d)) = etaTwist N b z from rfl,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d hd
  have nz : eta ((d:ℂ)*z) ≠ 0 := eta_ne_zero (dilatePoint d (Nat.pos_of_mem_divisors hd) z).im_pos
  rw [mul_add,zpow_add₀ nz]

theorem twistWeight_add {N : ℕ} {a b : ℕ → ℤ} (ha : ∑ d ∈ N.divisors, a d=0)
    (hb : ∑ d ∈ N.divisors, b d=0) : ∑ d ∈ N.divisors, (a+b) d=0 := by
  simp only [Pi.add_apply,Finset.sum_add_distrib,ha,hb,zero_add]

theorem twistGenerator_add {N : ℕ} (np : 0<N) (odd : Odd N) (a b : ℕ → ℤ)
    (ha : ∑ d ∈ N.divisors, a d=0) (hb : ∑ d ∈ N.divisors, b d=0) :
    (twistGenerator np odd (a+b) (twistWeight_add ha hb)).value =
      (twistGenerator np odd a ha).value * (twistGenerator np odd b hb).value := by
  let z : ℍ := ⟨Complex.I,by simp⟩
  apply (interiorGerm z).injective
  rw [map_mul,interiorGerm_generator,interiorGerm_generator,interiorGerm_generator]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (.of_forall fun q ↦ etaTwist_add N a b (ofComplex q))

theorem twistPattern_add (N : ℕ) (a b : ℕ → ℤ) : twistPattern N (a+b) = twistPattern N a + twistPattern N b := by
  funext n
  cases n with
  | zero => simp [twistPattern,EulerRoot.pattern]
  | succ n => simp only [Pi.add_apply,twistPattern_succ,etaExponent,Finset.sum_add_distrib,Int.cast_add]

end OggCES.J0.DyadicCharacter

