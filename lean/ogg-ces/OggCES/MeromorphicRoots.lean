import OggCES.HolomorphicRoots
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Roots of meromorphic functions on simply connected plane domains

Finite divisors may be divided pointwise and realized by a finite product
of linear factors. The remaining holomorphic nowhere-zero factor has a
holomorphic root. Equalities of meromorphic functions are asserted as
equalities of germs on punctured neighbourhoods.
-/

section
noncomputable section

namespace OggCES.J0

open Set Filter Function UpperHalfPlane
open scoped Topology Manifold MatrixGroups

/-- On an arbitrary simply connected open plane domain the continuous
root from the covering-space lifting theorem is holomorphic. -/
theorem exists_analytic_root_on {U : Set ℂ} (sc : IsSimplyConnected U) (op : IsOpen U)
    {f : ℂ → ℂ} (hol : AnalyticOnNhd ℂ f U) (nz : ∀ z ∈ U, f z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R U ∧ ∀ z, R z ^ n = f z := by
  obtain ⟨R,hR,pow⟩ := Complex.exists_continuousOn_pow_eq sc op hol.continuousOn
    (fun ⟨z,hz,h⟩ ↦ nz z hz h) hn.ne'
  refine ⟨R,?_,pow⟩
  apply DifferentiableOn.analyticOnNhd _ op
  intro z hz
  have nr : R z ≠ 0 := fun h ↦ nz z hz (by rw [←pow z, h, zero_pow hn.ne'])
  exact (HasDerivAt.of_comp_left ((hR z hz).continuousAt (op.mem_nhds hz))
    (hasDerivAt_pow n (R z)) (hol z hz).differentiableAt.hasDerivAt
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ nr)) (Eventually.of_forall pow)).differentiableAt.differentiableWithinAt

private noncomputable def factorizedRational (d : ℂ → ℤ) : ℂ → ℂ := ∏ᶠ u, (· - u) ^ d u

private theorem factorizedRational_root {d : ℂ → ℤ} (hd : d.HasFiniteSupport)
    (n : ℕ) (divides : ∀ z, (n : ℤ) ∣ d z) :
    (factorizedRational (fun z ↦ d z / n))^n = factorizedRational d := by
  classical
  have sub : (fun z ↦ d z / (n : ℤ)).support ⊆ hd.toFinset := by
    intro z hz
    apply hd.mem_toFinset.mpr
    intro h
    exact hz (by change d z / (n : ℤ) = 0; rw [h,Int.zero_ediv])
  simp only [factorizedRational]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hd.toFinset) (by
    rw [FactorizedRational.mulSupport]; exact sub),
    finprod_eq_prod_of_mulSupport_subset _ (s := hd.toFinset) (by
      rw [FactorizedRational.mulSupport]; exact fun _ h ↦ hd.mem_toFinset.mpr h),
    ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro a _
  rw [← zpow_natCast, ← zpow_mul, Int.ediv_mul_cancel (divides a)]

/-- A meromorphic function on a simply connected plane domain has a
meromorphic n-th root when its finite divisor is divisible by n. -/
theorem exists_meromorphic_root_of_finite_divisor {U : Set ℂ} (sc : IsSimplyConnected U)
    (op : IsOpen U) {f : ℂ → ℂ} (mer : MeromorphicOn f U)
    (nonzero : ∀ x : U, meromorphicOrderAt f x ≠ ⊤)
    (finite : (MeromorphicOn.divisor f U).support.Finite) {n : ℕ} (hn : 0 < n)
    (divides : ∀ x ∈ U, (n : ℤ) ∣ MeromorphicOn.divisor f U x) :
    ∃ R : ℂ → ℂ, MeromorphicOn R U ∧ R^n =ᶠ[codiscreteWithin U] f := by
  obtain ⟨g,hg,nz,eqn⟩ := mer.extract_zeros_poles nonzero finite
  obtain ⟨r,hr,pow⟩ := exists_analytic_root_on sc op hg (fun x hx ↦ nz ⟨x,hx⟩) hn
  let d := MeromorphicOn.divisor f U
  let φ := factorizedRational (fun z ↦ d z / (n : ℤ))
  refine ⟨φ*r,(FactorizedRational.meromorphicNFOn _ U).meromorphicOn.mul hr.meromorphicOn,?_⟩
  have hd (x : ℂ) : (n : ℤ) ∣ d x := by
    by_cases h : x ∈ U
    · exact divides x h
    · simp [d,h]
  have hφ : φ^n = factorizedRational d := factorizedRational_root finite n hd
  calc
    (φ*r)^n = φ^n*r^n := mul_pow _ _ _
    _ = factorizedRational d • g := by rw [hφ, show r^n = g from funext pow]; rfl
    _ =ᶠ[codiscreteWithin U] f := eqn.symm

/-- Specialization of the holomorphic character to the actual Möbius
action of the congruence subgroup Γ₀(N). Its kernel has index dividing n. -/
theorem exists_gammaZero_holomorphic_root (N n : ℕ) [NeZero n] {f : ℍ → ℂ}
    (hol : MDiff f) (nz : ∀ z, f z ≠ 0)
    (inv : ∀ g ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (g • z) = f z) :
    ∃ (R : ℍ → ℂ) (χ : CongruenceSubgroup.Gamma0 N →* rootsOfUnity n ℂ),
      MDiff R ∧ (∀ z, R z^n = f z) ∧ (∀ (g : CongruenceSubgroup.Gamma0 N) z,
      R (g.val • z) = (χ g : ℂˣ) * R z) ∧ χ.ker.FiniteIndex ∧ χ.ker.index ∣ n := by
  let : ContinuousConstSMul (CongruenceSubgroup.Gamma0 N) ℍ :=
    ⟨fun g ↦ continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g.val)⟩
  obtain ⟨R,χ,holR,pow,trans,fi⟩ := exists_holomorphic_root_character (n := n) hol nz
    (fun (g : CongruenceSubgroup.Gamma0 N) z ↦ inv g.val g.property z)
  refine ⟨R,χ,holR,pow,trans,fi,?_⟩
  rw [Subgroup.index_ker]
  exact (Subgroup.card_subgroup_dvd_card χ.range).trans (dvd_of_eq (Complex.card_rootsOfUnity n))

end OggCES.J0
