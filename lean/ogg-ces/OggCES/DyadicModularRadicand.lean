import OggCES.DyadicJacobianReduction
import OggCES.KummerRadicandEquiv
import RationalTorsionClasses

/-! # Rational radicands attached to the kernel of dyadic reduction -/

noncomputable section
open AlgebraicCurve Polynomial

namespace OggCES.Kummer

/-- A nonzero divided divisor class obstructs a root of every scalar twist,
even after the constant field has already been algebraically closed. -/
theorem irreducible_of_orders_of_nonzero_pic0 {k F : Type*} [Field k] [Field F] [Algebra k F]
    (p : ℕ) (hp : p.Prime) (D : Divisor.degZero (K := k) (F := F))
    (nonzero : Pic0.mk D ≠ 0) (u : Fˣ)
    (orders : ∀ v : Place k F, v.ord u.val = (p : ℤ) * D.val v) (c : kˣ) :
    Irreducible (X ^ p - C (algebraMap k F c.val * u.val)) := by
  apply X_pow_sub_C_irreducible_of_prime hp
  intro x hx
  have hc : algebraMap k F c.val ≠ 0 := (_root_.map_ne_zero _).mpr c.ne_zero
  have hx' : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hx
    exact (mul_ne_zero hc u.ne_zero) hx.symm
  apply nonzero
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨x, hx', fun v ↦ ?_⟩
  have ordc : v.ord (algebraMap k F c.val) = 0 :=
    v.ord_coe_unit (Units.map (algebraMap k v.toValuationSubring).toMonoidHom c)
  have h : (p : ℤ) * v.ord x = (p : ℤ) * D.val v := calc
    _ = v.ord (x^p) := by simpa only [zpow_natCast] using (v.ord_zpow x (p : ℤ)).symm
    _ = _ := by rw [hx, v.ord_mul hc u.ne_zero, ordc, zero_add, orders]
  exact (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h).symm

end OggCES.Kummer

namespace ModularCurve
open IsLocalRing
variable (N : ℕ) [NeZero N]
local notation "Qbar" => AlgebraicClosure ℚ
local notation "F₀" => modularFunctionFieldFull N
local notation "Fbar" => modularFunctionFieldBar N
local notation "ι" => rationalFunctionHom F₀

/-- For the specified invariant representative, choose the radicand over
the rational field. All its scalar twists are geometrically irreducible. -/
theorem exists_rational_radicand_of_divisor (D : Divisor.degZero (K := Qbar) (F := ↥Fbar))
    (fixed : ∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val)
    (nonzero : Pic0.mk D ≠ 0) (p : ℕ) (hp : p.Prime) (kill : p • Pic0.mk D = 0) :
    ∃ κ : F₀, κ ≠ 0 ∧ (∀ v : Place Qbar Fbar, v.ord (ι κ) = (p : ℤ) * D.val v) ∧
      ∀ c : Qbarˣ, Irreducible (X ^ p - C (algebraMap Qbar Fbar c.val * ι κ)) := by
  have principal : Divisor.IsPrincipal (p • D.val) := by
    change (p • D) ∈ Divisor.principal.addSubgroupOf Divisor.degZero
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [QuotientAddGroup.mk_nsmul]
    exact kill
  obtain ⟨κ, hκ, divκ⟩ := exists_rational_function_of_fixed_principal N _ principal
    (fun σ ↦ by rw [smul_comm, fixed])
  have orders (v : Place Qbar Fbar) : v.ord (ι κ) = (p : ℤ) * D.val v := by
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using (divκ v).symm
  exact ⟨κ, hκ, orders, OggCES.Kummer.irreducible_of_orders_of_nonzero_pic0 p hp D nonzero
    (Units.mk0 (ι κ) ((_root_.map_ne_zero _).mpr hκ)) orders⟩

/-- A nonzero rational torsion point in the dyadic reduction kernel of J₀(N)
at odd level supplies both the invariant divisor and the rational function
with twice that divisor. The corresponding quadratic cover is geometrically
connected at the generic point for every choice of nonzero constant. -/
theorem jZero_exists_dyadic_radicand (hN : ¬ 2 ∣ N) (A : ValuationSubring Qbar)
    (hA : A.LiesOverPrime 2) [CharP (ResidueField A) 2] (z : JZero N) (nonzero : z ≠ 0)
    (fixed : ∀ σ : Gal(Qbar/ℚ), σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := ↥Fbar), Pic0.mk D = z ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois F₀ σ • D.val = D.val) ∧
      ∃ κ : F₀, κ ≠ 0 ∧ (∀ v : Place Qbar Fbar, v.ord (ι κ) = 2 * D.val v) ∧
        ∀ c : Qbarˣ, Irreducible (X^2 - C (algebraMap Qbar Fbar c.val * ι κ)) := by
  obtain ⟨D, inv, hD⟩ := exists_fixed_divisor_representative_of_fixed_class N ⊤ z (fun σ _ ↦ fixed σ)
  have invariant (σ : Gal(Qbar/ℚ)) := inv σ (Subgroup.mem_top σ)
  have kill := jZero_two_nsmul_eq_zero_of_reduction_eq_zero N hN A hA z fixed torsion red
  exact ⟨D, hD, invariant, exists_rational_radicand_of_divisor N D invariant (hD ▸ nonzero)
    2 Nat.prime_two (hD ▸ kill)⟩

end ModularCurve
