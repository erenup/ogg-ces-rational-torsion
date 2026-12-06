import OggCES.IntegralLaurentPowerCongruence
import OggCES.DyadicTwistedEighthRational

/-! # Integral eta twists in the congruence tower at every level -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Function PowerSeries UpperHalfPlane ModularForm Filter CongruenceFourier TraceCongruence
  IntegralFourier CubicCharacter PadicDisc FourierDivisor
open scoped Topology Manifold

/-- The integral width-eight expansion and the rational modular eighth power
give congruence at even levels as well as odd ones. -/
theorem etaTwist_congruence_all {N : ℕ} (np : 0 < N) (c : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, c d = 0) : IsCongruenceMeromorphicFunction (etaTwist N c) := by
  obtain ⟨_, ⟨i, shape, _⟩, _, _⟩ := etaTwist_eighth_rational np c weight
  let V := etaUnitAtZero N (fun d ↦ 3*c d)
  let U := fun q : ℂ ↦ V (q^8)
  have hv : AnalyticAt ℂ V 0 := analyticAt_etaUnitAtZero .. 
  have hu : AnalyticAt ℂ U 0 :=
    (show AnalyticAt ℂ V ((fun q : ℂ ↦ q^8) 0) by simpa using hv).comp (f := fun q : ℂ ↦ q^8) (analyticAt_id.pow 8)
  have ht : taylorAtZero U = map (Int.castRingHom ℂ) (expand 8 (by decide) (twistSeries N c)) := by
    rw [show taylorAtZero U = expand 8 (by decide) (taylorAtZero V) from taylor_at_power hv (by decide),
      map_expand, taylor_etaUnitAtZero_eq_eulerProduct]
    rfl
  apply congruence_of_integral_laurent_power (by decide : 0 < 8) (by decide : 0 < 8)
    (etaProduct_holomorphic N _) ⟨⟨Complex.I, by simp⟩, etaProduct_ne_zero N (fun d ↦ 3*c d) _⟩ (shape ▸ i.modular)
    (twistOrder N c) U hu ⟨1, _, one_ne_zero, by rw [map_one, one_mul, ht]⟩
  intro z
  have q8 : Periodic.qParam 8 z^8 = Periodic.qParam 1 z := by
    simpa using CDT.qParam_power_at_width (a:=1) (n:=8) one_pos (by decide) z
  change etaTwist N c z = Periodic.qParam 8 z ^ twistOrder N c * etaUnitAtZero N (fun d ↦ 3*c d) (Periodic.qParam 8 z ^ 8)
  rw [q8, etaTwist_values]

/-- The common width is eight for every level, including 2-power levels. -/
def etaTwistGenerator {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    TowerGenerator where
  width := 8
  f := etaTwist N c
  modular := etaTwist_congruence_all np c w
  fourier := specialize ℂ (twistFraction N c)
  represents := etaTwist_represents N c

theorem etaTwistGenerator_of_odd {N : ℕ} (np : 0 < N) (odd : Odd N) (c : ℕ → ℤ)
    (w : ∑ d ∈ N.divisors, c d = 0) : etaTwistGenerator np c w = twistGenerator np odd c w := rfl

theorem etaTwistGenerator_fixed {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0)
    (σ : ℂ ≃+* ℂ) : coefficientEquiv σ (etaTwistGenerator np c w).value.val = (etaTwistGenerator np c w).value.val := by
  have eqn : (etaTwistGenerator np c w).value.val =
      laurentAt (w:=8) (by decide) (JFourier.asLaurent ℂ (twistFraction N c)) := (laurentAt_classical _ _).symm
  rw [eqn, laurentAt_galois, ← FourierBaseChange.coefficients_asLaurent ℂ, FourierGalois.act_rational]

theorem etaTwistGenerator_rational_eighth {N : ℕ} (np : 0 < N) (c : ℕ → ℤ) (w : ∑ d ∈ N.divisors, c d = 0) :
    ∃ u : Functions N, openDivisor np.ne' u = 0 ∧ fieldEmbedding N u.toMul.val = (etaTwistGenerator np c w).value^8 := by
  obtain ⟨u, ⟨i, hi, vi⟩, du, _⟩ := etaTwist_eighth_rational np c w
  refine ⟨u, du, ?_⟩
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  change interiorGerm z (rationalFixedEmbedding N u.toMul.val).val = _
  rw [← vi, map_pow, interiorGerm_generator, interiorGerm_generator]
  apply Subtype.ext
  exact Filter.Germ.coe_eq.mpr (.of_forall fun q ↦ congrFun hi (ofComplex q))

end OggCES.J0.DyadicCharacter

