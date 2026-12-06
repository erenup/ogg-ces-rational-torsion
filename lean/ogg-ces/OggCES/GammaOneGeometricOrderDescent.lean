import OggCES.GammaOneDegeneracyDegree
import OggCES.GammaOneDegeneracyOpen
import OggCES.GammaOneSupportedDescent
import OggCES.GammaOneRationalRepresentatives
import Theorems.Thm_AlgebraicCurve_Place_sum_ramificationIndexAlong_mul_inertiaDegAlong

/-! # Descent of the open divisor on the actual prime-power modular curves -/

noncomputable section

namespace OggCES.J1.Dilation

open AlgebraicCurve ModularCurve OggCES.J1.Cuspidal
local notation "C" => AlgebraicClosure ℚ

/-- For a finite separable map of curves of degree prime to n, n-divisibility
of the order of a pullback at every point above v implies n-divisibility at v. -/
theorem dvd_order_of_fiber {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F]
    [Algebra K E] [HasPrincipalDivisors K E] (φ : F →ₐ[K] E) (integ : φ.toRingHom.IsIntegral)
    (finite : FiniteAlong K φ) (sep : SeparableAlong K φ) {n : ℕ}
    (cop : n.Coprime (finrankAlong K φ)) (v : Place K F) (x : F)
    (above : ∀ w : Place K E, w.restrictAlong φ integ = v → (n:ℤ) ∣ w.ord (φ x)) :
    (n:ℤ) ∣ v.ord x := by
  classical
  apply cop.isCoprime.dvd_of_dvd_mul_left
  rw [← Place.sum_ramificationIndexAlong_mul_inertiaDegAlong φ integ finite sep v, Finset.sum_mul]
  apply Finset.dvd_sum
  intro w hw
  have eqn := Place.mem_fiberAlong.mp hw
  have dv := above w eqn
  rw [w.ord_restrictAlong φ integ, eqn] at dv
  rw [mul_right_comm]
  exact dvd_mul_of_dvd_left dv _

/-- In a rational prime-power descent, divisibility of the geometric open divisor
descends to the lower factor. -/
theorem geometric_orders_of_prime_descent {p M n : ℕ} [Fact p.Prime] [NeZero M] [NeZero (p*M)]
    (level : p ∣ M) (large : 3 ≤ M) (cop : p.Coprime n)
    {f h : x1FunctionField (p*M)} {g : x1FunctionField M} {c : ℚ}
    (hc : c ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (eqn : f = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^n)
    (orders : ∀ w : GeometricPlace (p*M), 0 ≤ w.ord (geometricJ (p*M)) →
      (n:ℤ) ∣ w.ord (rationalFunctionHom (x1FunctionField (p*M)) f))
    (v : GeometricPlace M) (hv : 0 ≤ v.ord (geometricJ M)) :
    (n:ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField M) g) := by
  let hlevel : M*p ∣ p*M := (Nat.mul_comm M p) ▸ dvd_refl _
  let β := x1LevelSubstBar C p hlevel
  let L := rationalFunctionHom (x1FunctionField M)
  let U := rationalFunctionHom (x1FunctionField (p*M))
  let _ : IsCurveOver C ↥(x1FunctionFieldBar (p*M)) := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C (p*M)
  have finite : FiniteAlong C β := finiteAlong_prime_substitution C hlevel
  have integral : β.toRingHom.IsIntegral := by
    let _ := algebraAlong β
    let _ : Module.Finite ↥(x1FunctionFieldBar M) ↥(x1FunctionFieldBar (p*M)) := finite
    exact fun x ↦ IsIntegral.of_finite _ x
  have sep : SeparableAlong C β := by
    let _ := algebraAlong β
    let _ : Module.Finite ↥(x1FunctionFieldBar M) ↥(x1FunctionFieldBar (p*M)) := finite
    exact inferInstanceAs (Algebra.IsSeparable ↥(x1FunctionFieldBar M) ↥(x1FunctionFieldBar (p*M)))
  have degree : n.Coprime (finrankAlong C β) := by
    rw [degree_prime_substitution hlevel level large]
    exact cop.symm.pow_right 2
  apply dvd_order_of_fiber β integral finite sep degree v (L g)
  intro w above
  have openW := geometric_open_over_substitution hlevel w integral (above ▸ hv)
  have subs : β (L g) = U (dilationPull (Fact.out : p.Prime).pos g) :=
    Subtype.ext (x1LevelSubstBar_dilationPull C g)
  let c' : x1FunctionFieldBar (p*M) := c
  have cn : c' ≠ 0 := by
    change (c : x1FunctionFieldBar (p*M)) ≠ 0
    exact_mod_cast hc
  have corder : w.ord c' = 0 := by
    change w.ord (c : x1FunctionFieldBar (p*M)) = 0
    rw [← map_ratCast (algebraMap C ↥(x1FunctionFieldBar (p*M))) c]
    exact ConstantReduction.ord_algebraMap w (by exact_mod_cast hc)
  have gn : β (L g) ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hg)
  have hn : U h ≠ 0 := (map_ne_zero _).mpr hh
  have power : w.ord ((U h)^n) = (n:ℤ) * w.ord (U h) := by
    simpa only [zpow_natCast] using w.ord_zpow (U h) (n:ℤ)
  have factor : U f = c' * β (L g) * (U h)^n := by
    rw [eqn,map_mul,map_mul,map_pow,map_ratCast,subs]
  have hi : (n:ℤ) ∣ w.ord (U f) := orders w openW
  rw [factor,w.ord_mul (mul_ne_zero cn gn) (pow_ne_zero _ hn),w.ord_mul cn gn,corder,zero_add,power] at hi
  exact (dvd_add_left (dvd_mul_right (n:ℤ) _)).mp hi

/-- The prime-power descent lemma ppD with the open-divisor condition on both
geometric modular curves. Here pM = p^(k+1) and M ≥ 3, covering every successive
pair in the manuscript for p ≥ 5. -/
theorem prime_power_geometric_descent {p M ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [NeZero M] [NeZero (p*M)] (level : p ∣ M) (large : 3 ≤ M) {k : ℕ}
    (pk : p*M = p^(k+1)) (cop : p.Coprime ℓ) (f : (x1FunctionField (p*M))ˣ)
    (orders : ∀ v : GeometricPlace (p*M), 0 ≤ v.ord (geometricJ (p*M)) →
      (ℓ:ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField (p*M)) f.val))
    (support : ∀ m > 0, ¬ p ∣ m → Fourier.pattern (p*M) ℓ (.ofMul f) m = 0) :
    ∃ g : x1FunctionField M, g ≠ 0 ∧
      (∀ v : GeometricPlace M, 0 ≤ v.ord (geometricJ M) →
        (ℓ:ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField M) g)) ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
        f.val = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^ℓ := by
  obtain ⟨g,hg,_,c,hc,h,hh,eqn⟩ := prime_power_descent_of_supported_pattern level pk cop f orders support
  exact ⟨g,hg,geometric_orders_of_prime_descent level large cop hc hg hh eqn orders,c,hc,h,hh,eqn⟩

/-- At precisely the successive levels in Lemma ppD, only the two distinct
primes, their size as in the manuscript, and the two conditions on f are needed. -/
theorem prime_power_descent_step (p ℓ k : ℕ) [Fact p.Prime] [Fact ℓ.Prime]
    (hp : 5 ≤ p) (distinct : ℓ ≠ p) :
    let M := p^(k+1)
    ∀ f : (x1FunctionField (p*M))ˣ,
      (∀ w : GeometricPlace (p*M), 0 ≤ w.ord (geometricJ (p*M)) →
        (ℓ:ℤ) ∣ w.ord (rationalFunctionHom (x1FunctionField (p*M)) f.val)) →
      (∀ m > 0, ¬ p ∣ m → Fourier.pattern (p*M) ℓ (.ofMul f) m = 0) →
      ∃ g : x1FunctionField M, g ≠ 0 ∧
        (∀ v : GeometricPlace M, 0 ≤ v.ord (geometricJ M) →
          (ℓ:ℤ) ∣ v.ord (rationalFunctionHom (x1FunctionField M) g)) ∧
        ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
          f.val = (c : x1FunctionField (p*M)) * dilationPull (Fact.out : p.Prime).pos g * h^ℓ := by
  dsimp only
  intro f orders support
  have level : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero _)
  have large : 3 ≤ p^(k+1) := (by omega : 3 ≤ p).trans
    (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) level)
  exact prime_power_geometric_descent level large (pow_succ' p (k+1)).symm
    ((Nat.coprime_primes Fact.out Fact.out).mpr distinct.symm) f orders support

end OggCES.J1.Dilation

