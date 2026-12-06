import OggCES.GeometricFourierPlaces
import OggCES.FiniteRootBounds
import RationalTorsionPatterns

/-!
# Fourier roots of a function representing rational primary torsion

The geometric divisor of a fixed primary torsion point supplies the open
orders used in both branches of the bounded-denominator argument.
-/

noncomputable section

namespace OggCES.J0.RationalFourier

open AlgebraicCurve IntegralFourier ModularCurve PadicDisc PowerSeries UpperHalfPlane
open scoped Polynomial Topology

local notation "Qbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

private theorem geometric_eq_fourier (f : jField N) :
    geometric N f = UpstreamModular.geometricFourierFunction Qbar N f := by
  apply Subtype.ext
  rw [coe_geometric, UpstreamModular.coe_geometricFourierFunction]
  rfl

omit [NeZero N] in
private theorem nonzero_fourier (f : (jField N)ˣ) : f.val.val ≠ 0 :=
  (map_ne_zero (jField N).subtype).mpr f.ne_zero

/-- A single function cuts out the prescribed multiple of a rational torsion
divisor and satisfies the open-divisor hypothesis on the rational normalization. -/
theorem exists_primary_fourier_open_orders {ℓ : ℕ} [Fact ℓ.Prime] (odd : 2 < ℓ)
    (x : JZero N) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N),
      Pic0.mk D = x ∧
      (∀ σ : Gal(Qbar/ℚ), arithmeticGalois (modularFunctionFieldFull N) σ • D.val = D.val) ∧
      ∃ f : (jField N)ˣ,
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f.val)) ∧
        (∀ n > 0, fourierPattern ℓ N (Additive.ofMul f) n =
          fourierPattern ℓ N (Additive.ofMul f) (levelPart N n)) ∧
        FourierDivisor.OrdersDivisible hn f.val (ℓ ^ a) := by
  obtain ⟨D, rep, inv, f, divf, pattern⟩ :=
    exists_levelPart_pattern_of_primary_point N Fact.out odd x fixed a kill
  refine ⟨D, rep, inv, f, divf, pattern, ?_⟩
  apply UpstreamModular.fourier_orders_of_geometric_places Qbar N f.val (nonzero_fourier N f)
  intro v
  rw [← geometric_eq_fourier, ← divf, Finsupp.smul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

/-- Local orders at all nonzero Tate parameters and a single clearing polynomial
at any prescribed finite family of primes for a primary torsion representative. -/
theorem exists_primary_disc_clearing {ℓ : ℕ} [Fact ℓ.Prime] (odd : 2 < ℓ)
    (x : JZero N) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ a • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N), Pic0.mk D = x ∧
      ∃ (f : (jField N)ˣ) (hf : f.val.val ≠ 0),
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ a • D.val) v = v.ord (geometric N f.val)) ∧
        (∀ (p : ℕ) [Fact p.Prime] (β : ℂ_[p]) (_ : β ≠ 0) (hb : ‖β‖ < 1),
          ((ℓ ^ a : ℕ) : ℤ) ∣ -WithZero.log
            (DiscCenter.germValuation β (integralGerm p ℂ_[p] β hb f.val.val))) ∧
        ∀ (ι : Type) [Fintype ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (A : ℤ[X]), A ≠ 0 →
          ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
            ∀ i, Nonempty (ClearingAt (fourierUnit (p i) f.val hf) (ℓ ^ a) P) := by
  obtain ⟨D, rep, _, f, divf, _, orders⟩ := exists_primary_fourier_open_orders N odd x fixed a kill
  have hf := nonzero_fourier N f
  refine ⟨D, rep, f, hf, divf, ?_, ?_⟩
  · intro p _ β nz hb
    exact FourierDivisor.integral_germ_order_dvd p ℂ_[p] hn f.val _ orders β nz hb
  · intro ι _ p _ A hA
    exact clearing_at_bad_primes hn (pow_pos (Fact.out : ℓ.Prime).pos a) f.val hf orders p A hA

/-- Both bounded-denominator conclusions for the actual function cutting out a
primary multiple of a divisor. The ordinary and translated roots exist at each
positive translation width; the respective pattern conditions give their bounds. -/
theorem exists_primary_fourier_roots {ℓ : ℕ} [Fact ℓ.Prime] (odd : 2 < ℓ)
    (x : JZero N) (fixed : ∀ σ : Gal(Qbar/ℚ), σ • x = x) (a : ℕ) (kill : ℓ ^ (a + 1) • x = 0) :
    ∃ D : Divisor.degZero (K := Qbar) (F := modularFunctionFieldBar N), Pic0.mk D = x ∧
      ∃ (f : (jField N)ˣ) (hf : f.val.val ≠ 0),
        (∀ v : Place Qbar (modularFunctionFieldBar N), (ℓ ^ (a + 1) • D.val) v = v.ord (geometric N f.val)) ∧
        ∀ r : ℕ, 0 < r → ∃ (F : ℂ → ℂ) (mer : MeromorphicOn F {z | 0 < z.im}),
          (∀ z : ℍ, ComplexFourier.rationalRealization (Nat.pos_of_ne_zero hn) z (FourierDivisor.function hn f.val) =
            DiscCenter.germOf (z : ℂ) F (mer _ z.im_pos)) ∧
          ∃ (R : CuspRoot ℓ F) (T : CuspRoot ℓ (LargePrime.quotientOfTranslate r F))
            (b : ℤ) (c : ℚ), c ≠ 0 ∧
          (Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ f.val hf)) = 0 →
            ∀ A : ℤ[X], A ≠ 0 → ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
              BoundedGerm R.germ ℓ ((R.width : ℤ) * b) (c : ℂ)
                (expand R.width R.width_pos.ne' (map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)))) ∧
          ((∀ m > 0, ¬ r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ f.val hf)) m = 0) →
            ∀ A : ℤ[X], A ≠ 0 → ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧
              let S := map (Int.castRingHom ℂ) (PoleClearing.integralClearingForm P)
              BoundedGerm T.germ ℓ 0 (RationalTranslation.phase r ^ b)
                (expand T.width T.width_pos.ne' (S * rescale (RationalTranslation.phase r) S))) := by
  obtain ⟨D, rep, _, f, divf, _, orders⟩ := exists_primary_fourier_open_orders N odd x fixed (a + 1) kill
  have hf := nonzero_fourier N f
  have mult : (ℓ : ℤ) ∣ ((ℓ ^ (a + 1) : ℕ) : ℤ) := by
    exact_mod_cast (dvd_pow_self ℓ (Nat.succ_ne_zero a))
  exact ⟨D, rep, f, hf, divf, fun r hr ↦ roots_with_bounded_coefficients
    (Nat.pos_of_ne_zero hn) hr f.val hf (fun w ↦ mult.trans (orders w))⟩

end OggCES.J0.RationalFourier
