module

public import OggCES.EtaEulerCoordinates

/-! # Comparisons with rational functions on a modular curve

The q-expansion principle is recorded for arbitrary complex functions
satisfying the stated analytic conditions. It takes no prescribed
residue pattern as input. The eta construction supplies such functions.
-/

@[expose] public section
noncomputable section

namespace OggCES.J0.LargePrime

open UpperHalfPlane Function
open scoped MatrixGroups Manifold

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]

def Allowed (v : F →+ Y) (ℓ : ℕ) (f : F) : Prop := ∃ y, v f = ℓ • y

def Splits (v : F →+ Y) (ℓ : ℕ) (f : F) : Prop := ∃ u h, v u = 0 ∧ f = u + ℓ • h

/-- A rational realization of analytic modular functions that are units on
the open curve, together with comparison of their integral Euler products. -/
structure AnalyticComparison (ℓ L : ℕ) [Fact ℓ.Prime] (v : F →+ Y) (pat : F →+ (ℕ → ZMod ℓ)) where
  represents : F → (ℍ → ℂ) → Prop
  rationalLift : ∀ (H : ℍ → ℂ) (b : ℤ) (u : (PowerSeries ℤ)ˣ),
    MDiff H → (∀ z, H z ≠ 0) →
    (∀ g : SL(2,ℤ), g ∈ CongruenceSubgroup.Gamma0 L → ∀ z : ℍ, H (g • z) = H z) →
    (∀ g : SL(2,ℤ), MeromorphicAt
      (cuspFunction (gammaZeroCuspWidth L g) (fun z : ℍ ↦ H (g • z))) 0) →
    PowerSeries.constantCoeff u.val = 1 →
    AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b)) 0 →
    qExpansion 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b) =
      PowerSeries.map (Int.castRingHom ℂ) u.val → ∃ f, represents f H
  open_divisor : ∀ f H, represents f H → MDiff H → (∀ z, H z ≠ 0) → v f = 0
  integral_expansion : ∀ f H, represents f H → ∀ (b : ℤ) (u : (PowerSeries ℤ)ˣ),
    PowerSeries.constantCoeff u.val = 1 →
    AnalyticAt ℂ (cuspFunction 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b)) 0 →
    qExpansion 1 (fun z : ℍ ↦ H z / (Periodic.qParam 1 z)^b) =
      PowerSeries.map (Int.castRingHom ℂ) u.val → ∀ n > 0,
    pat f n = EulerRoot.pattern ℓ (PowerSeries.map (Int.castRingHom ℤ_[ℓ]) u.val) n

/-- Analytic and arithmetic comparison transfers the *same* integral eta
product (including its actual cusp expansion) to the given function group. -/
theorem AnalyticComparison.realize {ℓ L : ℕ} [Fact ℓ.Prime] {v : F →+ Y} {pat : F →+ (ℕ → ZMod ℓ)}
    (A : AnalyticComparison ℓ L v pat) (hL : 0 < L) (hp : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (ε : ℕ → ZMod ℓ) (hε : ε L = 0) :
    ∃ f, v f = 0 ∧ ∀ n > 0, pat f n = ε (n.gcd L) := by
  obtain ⟨a,b,u,_,he,hol,nz,inv,prod,cusps,h1,expan⟩ :=
    exists_integral_etaProduct_with_prescribed_pattern L ℓ hL hp h5 ε hε
  have holq := (analyticAt_etaUnitAtZero L _).congr (normalizedEtaProduct_germ_of_values L _ b
    (fun z ↦ (prod z).unique (etaEuler_hasProd L _ z))).symm
  obtain ⟨f, hf⟩ := A.rationalLift _ b u hol nz inv (fun g ↦ (cusps g).1) h1 holq expan
  refine ⟨f, A.open_divisor f _ hf hol nz, fun n hn ↦ ?_⟩
  rw [A.integral_expansion _ _ hf b u h1 holq expan n hn,
    padic_pattern_of_eta_qExpansion ℓ u.val expan
      (fun z ↦ (prod z).unique (etaEuler_hasProd L _ z)) n hn, he]

/-- Level inclusion and the translated product, as operations on functions
and on open divisors. The norm formula is only required on allowed functions. -/
structure TranslationNorm {F' Y' : Type*} [AddCommGroup F'] [AddCommGroup Y']
    (ℓ r : ℕ) [Fact ℓ.Prime] (v : F →+ Y) (v' : F' →+ Y')
    (pat : F →+ (ℕ → ZMod ℓ)) (pat' : F' →+ (ℕ → ZMod ℓ)) where
  lift : F →+ F'
  norm : F →+ F'
  liftDiv : Y →+ Y'
  normDiv : Y →+ Y'
  lift_divisor : ∀ f, v' (lift f) = liftDiv (v f)
  norm_divisor : ∀ f, v' (norm f) = normDiv (v f)
  lift_pattern : ∀ f n, 0 < n → pat' (lift f) n = pat f n
  norm_pattern : ∀ f, Allowed v ℓ f → ∀ n > 0, pat' (norm f) n = patternB r (patternU r (pat f)) n

/-- Form the depleted function by dividing the inclusion of f by an explicit
integer power of its translated product. -/
theorem TranslationNorm.deplete {F' Y' : Type*} [AddCommGroup F'] [AddCommGroup Y']
    {ℓ r : ℕ} [Fact ℓ.Prime] {v : F →+ Y} {v' : F' →+ Y'}
    {pat : F →+ (ℕ → ZMod ℓ)} {pat' : F' →+ (ℕ → ZMod ℓ)}
    (T : TranslationNorm ℓ r v v' pat pat') (f : F) (hf : Allowed v ℓ f) :
    ∃ flat, Allowed v' ℓ flat ∧ ∀ n > 0, pat' flat n = depletion r (pat f) n := by
  let m := (r : ZMod ℓ)⁻¹.val
  obtain ⟨y, hy⟩ := hf
  refine ⟨T.lift f - m • T.norm f, ⟨T.liftDiv y - m • T.normDiv y, ?_⟩, ?_⟩
  · simp only [map_sub, map_nsmul, T.lift_divisor, T.norm_divisor, hy, smul_sub]
    rw [smul_comm m ℓ]
  · intro n hn
    rw [map_sub, map_nsmul]
    change pat' (T.lift f) n - m • (pat' (T.norm f) n) = _
    rw [T.lift_pattern _ n hn, T.norm_pattern f ⟨y,hy⟩ n hn, nsmul_eq_mul,
      show (m : ZMod ℓ) = (r : ZMod ℓ)⁻¹ from ZMod.natCast_zmod_val _]
    rfl

/-- Pullback of open divisors. Above each lower point there is an upstairs
valuation with ramification index 1, 2, or 3 (the elliptic stabilizer bound).
Only one valuation above each point is required. -/
structure PullbackOrders {F' Y' : Type*} [AddCommGroup F'] [AddCommGroup Y']
    (v : F →+ Y) (v' : F' →+ Y') (pull : F →+ F') where
  Point : Type
  coords : Y ≃+ (Point →₀ ℤ)
  onDivisors : Y →+ Y'
  compatible : ∀ f, v' (pull f) = onDivisors (v f)
  above : ∀ x : Point, ∃ (e : ℕ) (w : Y' →+ ℤ), 0 < e ∧ e ≤ 3 ∧
    ∀ d, w (onDivisors d) = (e : ℤ) * coords d x

theorem PullbackOrders.pullUnit {F' Y' : Type*} [AddCommGroup F'] [AddCommGroup Y']
    {v : F →+ Y} {v' : F' →+ Y'} {pull : F →+ F'} (P : PullbackOrders v v' pull)
    {u : F} (hu : v u = 0) : v' (pull u) = 0 := by
  rw [P.compatible, hu, map_zero]

/-- Divisibility by a prime at least five descends to the lower divisor.
After cancelling each ramification index, divide the coefficients of the
finitely supported divisor by ℓ and transport it back through the coordinates. -/
theorem PullbackOrders.allowed_of_pull {F' Y' : Type*} [AddCommGroup F'] [AddCommGroup Y']
    {v : F →+ Y} {v' : F' →+ Y'} {pull : F →+ F'} (P : PullbackOrders v v' pull)
    {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) {g : F} (h : Allowed v' ℓ (pull g)) : Allowed v ℓ g := by
  obtain ⟨y,hy⟩ := h
  rw [P.compatible] at hy
  let d := P.coords (v g)
  have dvd (x : P.Point) : (ℓ : ℤ) ∣ d x := by
    obtain ⟨e,w,he,he3,hw⟩ := P.above x
    have hn : (e : ZMod ℓ) ≠ 0 := by
      intro hzero
      have := Nat.le_of_dvd he ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      omega
    have eqn : (e : ℤ) * d x = (ℓ : ℤ) * w y := by
      rw [← hw (v g), hy, map_nsmul, nsmul_eq_mul]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have en := congrArg (Int.cast (R := ZMod ℓ)) eqn
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at en
    exact (mul_eq_zero.mp en).resolve_left hn
  let divided := d.mapRange (fun z ↦ z / (ℓ : ℤ)) (Int.zero_ediv _)
  refine ⟨P.coords.symm divided, P.coords.injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  ext x
  change d x = ℓ • (d x / (ℓ : ℤ))
  rw [nsmul_eq_mul, Int.mul_ediv_cancel' (dvd x)]

end OggCES.J0.LargePrime
