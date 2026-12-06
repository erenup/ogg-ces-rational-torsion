import OggCES.TraceCongruence
import OggCES.AnalyticJ

/-! # Translation by a rational number on a principal congruence subgroup -/

section
noncomputable section

namespace OggCES.J0.RationalTranslation

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane CongruenceSubgroup ModularForm TraceCongruence Function
open scoped MatrixGroups Manifold

private theorem slash_pow (n : ℕ) (k : ℤ) (A : SL(2, ℤ)) (f : ℍ → ℂ) :
    (f ^ n) ∣[n * k] A = (f ∣[k] A) ^ n := by
  induction n with
  | zero => ext z; simp [SL_slash_apply]
  | succ n ih => simp only [pow_succ, Nat.cast_succ, add_mul, one_mul, mul_slash_SL2, ih]

/-- Pullback by the rational translation `z ↦ z + 1/r`. -/
def translate (r : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ := f ((r : ℝ)⁻¹ +ᵥ z)

theorem translation_slash (u : ℝ) (f : ℍ → ℂ) (k : ℤ) :
    f ∣[k] (upperRightHom u) = fun z ↦ f (u +ᵥ z) := by
  have detU : ((upperRightHom u).det : ℝ) = 1 := by
    change (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
    simp
  have act (z : ℍ) : upperRightHom u • z = u +ᵥ z := by
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by simp)]
    change (((1 : ℝ) : ℂ) * z + u) / (((0 : ℝ) : ℂ) * z + (1 : ℝ)) = _
    simp [coe_vadd, add_comm]
  funext z
  rw [slash_apply, act]
  have den : denom (upperRightHom u) z = 1 := by
    change ((0 : ℝ) : ℂ) * z + (1 : ℝ) = 1
    simp
  rw [den, detU]
  simp [σ]

/-- At level `M*r²`, conjugating an integral matrix by the translation `1/r`
gives an integral matrix congruent to the identity modulo `M`. -/
theorem translation_conjugate {M r : ℕ} (hr : 0 < r) {g : SL(2,ℤ)}
    (hg : g ∈ Gamma (M * r ^ 2)) : ∃ s ∈ Gamma M,
    (s : GL (Fin 2) ℝ) * upperRightHom (r : ℝ)⁻¹ = upperRightHom (r : ℝ)⁻¹ * g := by
  let n := M * r ^ 2
  have entries := Gamma_mem.mp hg
  have diag {x : ℤ} (hx : (x : ZMod n) = 1) : ∃ a : ℤ, x = 1 + n * a := by
    have d : (n : ℤ) ∣ x - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [hx])
    obtain ⟨a, ha⟩ := d
    exact ⟨a, by omega⟩
  obtain ⟨a, ha⟩ := diag entries.1
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp entries.2.1
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp entries.2.2.1
  obtain ⟨d, hd⟩ := diag entries.2.2.2
  let S : Matrix (Fin 2) (Fin 2) ℤ :=
    !![1 + M * (r ^ 2 * a + r * c), M * (r ^ 2 * b + r * (d - a) - c);
       M * (r ^ 2 * c), 1 + M * (r ^ 2 * d - r * c)]
  have detS : S.det = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two, ha, hb, hc, hd] at h
    dsimp [n] at h
    rw [Matrix.det_fin_two]
    dsimp [S]
    linear_combination h
  let s : SL(2,ℤ) := ⟨S, detS⟩
  have mem : s ∈ Gamma M := by
    apply Gamma_mem.mpr
    simp [s, S]
  refine ⟨s, mem, ?_⟩
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  apply Units.ext
  change (S.map (Int.cast : ℤ → ℝ)) * !![1, (r : ℝ)⁻¹; 0, 1] =
    !![1, (r : ℝ)⁻¹; 0, 1] * g.val.map (Int.cast : ℤ → ℝ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, S, ha, hb, hc, hd, n] <;> field_simp <;> ring

/-- Translation preserves the weight and changes the exhibited principal level to `M*r²`. -/
theorem translate_invariant {M r : ℕ} (hr : 0 < r) {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ g ∈ Gamma M, f ∣[k] g = f) (g : SL(2,ℤ)) (hg : g ∈ Gamma (M * r ^ 2)) :
    translate r f ∣[k] g = translate r f := by
  obtain ⟨s, hs, he⟩ := translation_conjugate hr hg
  let U := upperRightHom (r : ℝ)⁻¹
  change (fun z ↦ f ((r : ℝ)⁻¹ +ᵥ z)) ∣[k] g = (fun z ↦ f ((r : ℝ)⁻¹ +ᵥ z))
  rw [← translation_slash (r : ℝ)⁻¹ f k, SL_slash, ← SlashAction.slash_mul,
    ← he, SlashAction.slash_mul]
  exact congrArg (fun F : ℍ → ℂ ↦ F ∣[k] U) (hf s hs)

theorem congruence_translate {r : ℕ} (hr : 0 < r) {k : ℤ} {f : ℍ → ℂ}
    (hf : f ∈ congruence k) : translate r f ∈ congruence k := by
  obtain ⟨M, hM, inv⟩ := hf
  exact ⟨M * r ^ 2, Nat.mul_pos hM (pow_pos hr 2), translate_invariant hr inv⟩

/-- Translation gives a bundled holomorphic modular form at the explicit principal
level. Rationality of the translation ensures boundedness at every rational cusp. -/
def translatedModularForm {M r : ℕ} (hM : 0 < M) (hr : 0 < r)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (f : ModularForm Γ k)
    (hf : ∀ g ∈ Gamma M, (f : ℍ → ℂ) ∣[k] g = f) : ModularForm (Gamma (M * r ^ 2)) k where
  toFun := translate r f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    exact translate_invariant hr hf g hg
  holo' := by
    change MDiff (fun z : ℍ ↦ f ((r : ℝ)⁻¹ +ᵥ z))
    rw [← translation_slash _ _ k]
    exact f.holo'.slash k _
  bdd_at_cusps' := by
    intro c hc
    let _ : NeZero (M * r ^ 2) := ⟨(Nat.mul_pos hM (pow_pos hr 2)).ne'⟩
    change OnePoint.IsBoundedAt c (fun z ↦ f ((r : ℝ)⁻¹ +ᵥ z)) k
    rw [← translation_slash _ _ k, ← OnePoint.IsBoundedAt.smul_iff]
    apply f.bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc ⊢
    obtain ⟨x, rfl⟩ := hc
    refine ⟨upperRightHom (r : ℚ)⁻¹ • x, ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Translating the Fourier series multiplies its n-th coefficient by the n-th
power of the translation factor. -/
theorem expansion_translate {h r : ℕ} {a : ℕ → ℂ} {f : ℍ → ℂ} (he : Expansion h a f) :
    Expansion h (fun n ↦ a n * Periodic.qParam h ((r : ℝ)⁻¹ : ℝ) ^ n) (translate r f) := by
  intro z
  have factor : Periodic.qParam h (((r : ℝ)⁻¹ +ᵥ z : ℍ) : ℂ) =
      Periodic.qParam h ((r : ℝ)⁻¹ : ℝ) * Periodic.qParam h z := by
    rw [coe_vadd]
    simp only [Periodic.qParam, mul_add, add_div, Complex.exp_add]
  simpa only [factor, mul_pow, mul_assoc, translate] using he ((r : ℝ)⁻¹ +ᵥ z)

/-- The polynomial clearing factor `P(j(z)) P(j(z+1/r))` used for a translated root. -/
def clearingFunction (r : ℕ) (P : Polynomial ℤ) : ℍ → ℂ :=
  let f := fun z : ℍ ↦ P.eval₂ (Int.castRingHom ℂ) (analyticJ z)
  f * translate r f

theorem clearingFunction_invariant {r : ℕ} (hr : 0 < r) (P : Polynomial ℤ)
    (g : SL(2,ℤ)) (hg : g ∈ Gamma (r ^ 2)) :
    clearingFunction r P ∣[(0 : ℤ)] g = clearingFunction r P := by
  let f := fun z : ℍ ↦ P.eval₂ (Int.castRingHom ℂ) (analyticJ z)
  have inv (t : SL(2,ℤ)) : f ∣[(0 : ℤ)] t = f := by
    ext z
    rw [SL_slash_apply]
    simp only [neg_zero, zpow_zero, mul_one, f, analyticJ_invariant]
  have tr := translate_invariant (M := 1) hr (fun t _ ↦ inv t) g (by simpa using hg)
  change (f * translate r f) ∣[(0 : ℤ) + 0] g = _
  rw [mul_slash_SL2, inv, tr]
  rfl

/-- The actual denominator `Δ(z)^(2d) P(j(z)) P(j(z+1/r))` has congruence
level `r²` and weight `24d`. -/
theorem discriminant_clearing_invariant {r : ℕ} (hr : 0 < r) (P : Polynomial ℤ) (d : ℕ)
    (g : SL(2,ℤ)) (hg : g ∈ Gamma (r ^ 2)) :
    ((discriminant ^ (2*d)) * clearingFunction r P) ∣[(24 : ℤ) * d] g =
      discriminant ^ (2*d) * clearingFunction r P := by
  have weight : (24 : ℤ) * d = ((2*d : ℕ) : ℤ)*12 + 0 := by push_cast; ring
  rw [weight, mul_slash_SL2, slash_pow, clearingFunction_invariant hr P g hg]
  rw [SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant g]

/-- The ratio of a translated form to the original form has weight zero at the
specified common level, including zeros of the denominator under totalized division. -/
theorem translate_ratio_invariant {M r : ℕ} (hr : 0 < r) {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ g ∈ Gamma M, f ∣[k] g = f) (g : SL(2,ℤ)) (hg : g ∈ Gamma (M * r ^ 2)) :
    (translate r f / f) ∣[(0 : ℤ)] g = translate r f / f := by
  ext z
  have a := congrFun (translate_invariant hr hf g hg) z
  have b := congrFun (hf g (gamma_anti (dvd_mul_right M _) hg)) z
  rw [SL_slash_apply] at a b ⊢
  simp only [neg_zero, zpow_zero, mul_one, Pi.div_apply]
  rw [← a, ← b, mul_div_mul_right _ _ (zpow_ne_zero _ (denom_ne_zero _ z))]

end OggCES.J0.RationalTranslation
