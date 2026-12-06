import OggCES.BadPlaceBounds
import OggCES.UpstreamDiscPlaces
import OggCES.UpstreamJacobianGalois

/-!
# Simultaneous local clearing for a rational torsion class

A rational torsion point gives a degree-zero divisor on the rational
normalization. A multiple of that divisor is principal over the rationals.
The corresponding rational Fourier function has a single clearing polynomial
for the distinguished factors at any prescribed finite family of primes.
-/

section

noncomputable section

namespace OggCES.J0.UpstreamModular

open CompactChart CompactWeil GlobalTate NormalizedCharts

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

/-- A function cutting out a principal multiple of a rational torsion divisor
has divisible order at every point of the rational finite-j chart. -/
theorem exists_torsion_representative_open_orders (x : rationalJZero N) (m : ℕ)
    (kill : m • x = 0) :
    ∃ D : degreeZero ℚ N hn,
      (QuotientAddGroup.mk' (principal ℚ N hn).range) D.val = (rationalJacobianEquiv N x).val ∧
      ∃ u : (field ℚ N hn)ˣ, fourierPrincipal ℚ N hn (Additive.ofMul u) = m • D.val ∧
        ∃ (f : IntegralFourier.jField N) (_ : f.val ≠ 0),
          FourierDivisor.function hn f = u.val ∧ FourierDivisor.OrdersDivisible hn f m := by
  let y := rationalJacobianEquiv N x
  obtain ⟨d, degree, rep⟩ := y.property
  have annihilated : m • y.val = 0 := by
    have h : m • y = 0 := (map_nsmul (rationalJacobianEquiv N) m x).symm.trans
      ((congrArg (rationalJacobianEquiv N) kill).trans (map_zero _))
    exact congrArg Subtype.val h
  have hp : m • d ∈ (principal ℚ N hn).range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' (principal ℚ N hn).range) (m • d) = 0
    rw [map_nsmul, rep]
    exact annihilated
  rw [← fourierRange N hn ℚ] at hp
  obtain ⟨u, divu⟩ := hp
  let e := Degeneracy.fourierEquiv hn
  let f := e.symm u.toMul.val
  have ef : FourierDivisor.function hn f = u.toMul.val := e.apply_symm_apply _
  have nonzero : f ≠ 0 := (map_ne_zero e.symm).mpr u.toMul.ne_zero
  have hf : f.val ≠ 0 := (map_ne_zero (IntegralFourier.jField N).subtype).mpr nonzero
  have orders : FourierDivisor.OrdersDivisible hn f m := by
    intro v
    refine ⟨d (finitePoint ℚ N hn v), ?_⟩
    have ht := DFunLike.congr_fun divu (finitePoint ℚ N hn v)
    change fourierPrincipal ℚ N hn (Additive.ofMul u.toMul) _ = _ at ht
    rw [fourierPrincipal_finite, Finsupp.smul_apply, nsmul_eq_mul] at ht
    rw [ef]
    exact ht
  exact ⟨⟨d, degree⟩, rep, u.toMul, divu, f, hf, ef, orders⟩

/-- A rational torsion class has a rational Fourier representative for its
principal multiple. The same representative gives divisibility on every
punctured Tate disc and simultaneous clearing at each finite set of primes. -/
theorem exists_torsion_representative_local_clearing (x : rationalJZero N) (m : ℕ)
    (hm : 0 < m) (kill : m • x = 0) :
    ∃ D : degreeZero ℚ N hn,
      (QuotientAddGroup.mk' (principal ℚ N hn).range) D.val = (rationalJacobianEquiv N x).val ∧
      ∃ u : (field ℚ N hn)ˣ, fourierPrincipal ℚ N hn (Additive.ofMul u) = m • D.val ∧
        ∃ (f : IntegralFourier.jField N) (hf : f.val ≠ 0), FourierDivisor.function hn f = u.val ∧
          (∀ (p : ℕ) [Fact p.Prime] (β : ℂ_[p]) (_ : β ≠ 0) (hβ : ‖β‖ < 1),
            (m : ℤ) ∣ -WithZero.log (DiscCenter.germValuation β (tateGerm p ℂ_[p] N β hβ
              ((fieldEquiv ℂ_[p] N).symm (FourierGalois.rationalInclusion ℂ_[p] N hn u.val))))) ∧
          ∀ (ι : Type) [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (A : Polynomial ℤ), A ≠ 0 →
            ∃ P : Polynomial ℤ, P ≠ 0 ∧ A ∣ P ∧
              ∀ i, Nonempty (PadicDisc.ClearingAt (PadicDisc.fourierUnit (p i) f hf) m P) := by
  obtain ⟨D, rep, u, divu, f, hf, ef, orders⟩ :=
    exists_torsion_representative_open_orders N x m kill
  refine ⟨D, rep, u, divu, f, hf, ef, ?_, ?_⟩
  · intro p _ β nz hβ
    rw [← ef, tateGerm_rationalFunction]
    exact FourierDivisor.integral_germ_order_dvd p ℂ_[p] hn f m orders β nz hβ
  · intro ι _ p _ A hA
    exact PadicDisc.clearing_at_bad_primes hn hm f hf orders p A hA

end OggCES.J0.UpstreamModular
