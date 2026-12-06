import OggCES.PatternZero
import OggCES.EulerRoot

/-! # From zero pattern to a rational power

A formal root of the ℓ-adic unit part is obtained in Lean from its Euler
coordinates. The passage to a root in a congruence field is the analytic
input of the paper's root lemma. Both subsequent field descents are proved.
-/

section
noncomputable section

namespace OggCES.J0.LargePrime

open KummerGalois

variable {F Y : Type*} [AddCommGroup F] [AddCommGroup Y]

/-- The function-field and reciprocity data for an upper function at its
chosen level. The three fields and the congruence level can vary with f. -/
structure CongruenceModel (ℓ : ℕ) (v : F →+ Y) (f : F) where
  K : Type
  E : Type
  L : Type
  [fieldK : Field K]
  [fieldE : Field E]
  [fieldL : Field L]
  [ratK : Algebra ℚ K]
  [ratE : Algebra ℚ E]
  [constants : Algebra (AlgebraicClosure ℚ) E]
  [geom : Algebra K E]
  [up : Algebra E L]
  [towerK : IsScalarTower ℚ K E]
  [towerC : IsScalarTower ℚ (AlgebraicClosure ℚ) E]
  [galoisK : IsGalois K E]
  [galoisE : IsGalois E L]
  functions : F ≃+ Additive Kˣ
  constantDiv : ∀ c : ℚˣ, v (functions.symm (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom c))) = 0
  q : E →ₐ[AlgebraicClosure ℚ] LaurentSeries (AlgebraicClosure ℚ)
  coefficients : ∀ g : Gal(E/K), ∃ τ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ,
    (∀ c, g (algebraMap (AlgebraicClosure ℚ) E c) = algebraMap (AlgebraicClosure ℚ) E (τ c)) ∧
    ∀ x i, (q (g x)).coeff i = τ ((q x).coeff i)
  c : ℚˣ
  leading : (q (algebraMap K E ((functions f).toMul : K))).leadingCoeff =
    algebraMap ℚ (AlgebraicClosure ℚ) (c : ℚ)
  level : ℕ
  pos : 0 < level
  divides : ℓ ∣ level
  reciprocity : ∀ (a : (ZMod level)ˣ) (γ : Gal(AlgebraicClosure ℚ/ℚ)),
    ((ZMod.unitsMap divides a : (ZMod ℓ)ˣ) : ZMod ℓ) = 2 →
    (∀ ζ, ζ^level = 1 → γ ζ = ζ ^ ((a^2 : (ZMod level)ˣ) : ZMod level).val) →
    ∃ (σ : L ≃+* L) (t : Gal(L/E)),
      (∀ (g : Gal(L/E)) (x : Lˣ), (Units.mapEquiv σ.toMulEquiv) (g • x) = (t*g*t⁻¹) • (Units.mapEquiv σ.toMulEquiv) x) ∧
      (∀ z, σ (algebraMap E L (algebraMap (AlgebraicClosure ℚ) E z)) =
        algebraMap E L (algebraMap (AlgebraicClosure ℚ) E (γ z))) ∧
      σ (algebraMap E L (algebraMap K E ((functions f).toMul : K))) =
        algebraMap E L (algebraMap K E ((functions f).toMul : K))

attribute [instance] CongruenceModel.fieldK CongruenceModel.fieldE CongruenceModel.fieldL
  CongruenceModel.ratK CongruenceModel.ratE CongruenceModel.constants CongruenceModel.geom
  CongruenceModel.up CongruenceModel.towerK CongruenceModel.towerC CongruenceModel.galoisK CongruenceModel.galoisE

def CongruenceModel.image {ℓ : ℕ} {v : F →+ Y} {f : F} (R : CongruenceModel ℓ v f) : R.Lˣ :=
  Units.map (algebraMap R.E R.L).toMonoidHom (Units.map (algebraMap R.K R.E).toMonoidHom (R.functions f).toMul)

def CongruenceModel.rationalConstant {ℓ : ℕ} {v : F →+ Y} {f : F} (R : CongruenceModel ℓ v f) : F :=
  R.functions.symm (Additive.ofMul (Units.map (algebraMap ℚ R.K).toMonoidHom R.c))

/-- The root itself can be supplied by an analytic theorem or transported
through a coordinate change from a geometric field tower. -/
structure CongruenceRoot (ℓ : ℕ) (v : F →+ Y) (f : F) where
  model : CongruenceModel ℓ v f
  root : model.Lˣ
  power : root ^ ℓ = model.image

theorem CongruenceModel.factorization {ℓ : ℕ} {v : F →+ Y} {f : F} (R : CongruenceModel ℓ v f)
    (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) (root : R.Lˣ) (power : root^ℓ = R.image) :
    ∃ h : F, f = R.rationalConstant + ℓ • h := by
  let _ : NeZero ℓ := ⟨hp.ne_zero⟩
  let _ : NeZero (ℓ : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let C := AlgebraicClosure ℚ
  let P := CyclotomicField ℓ ℚ
  let _ : IsCyclotomicExtension {ℓ} ℚ P := CyclotomicField.isCyclotomicExtension ℓ ℚ
  let emb : P →ₐ[ℚ] C := IsAlgClosed.lift
  let ζ := emb (IsCyclotomicExtension.zeta ℓ ℚ P)
  have hζ : IsPrimitiveRoot ζ ℓ :=
    (IsCyclotomicExtension.zeta_spec ℓ ℚ P).map_of_injective emb.injective
  obtain ⟨a,γ,ha,action,four⟩ := exists_cyclotomic_square R.pos hp h5 R.divides
  obtain ⟨σ,t,hinner,hconst,hfixed⟩ := R.reciprocity a γ ha action
  have cycl (w : R.Lˣ) (hw : w^ℓ = 1) : (Units.mapEquiv σ.toMulEquiv) w = w^4 := by
    let j := (algebraMap R.E R.L).comp (algebraMap C R.E)
    have hprim := hζ.map_of_injective j.injective
    obtain ⟨n, _, hn⟩ := hprim.eq_pow_of_pow_eq_one (show (w : R.L)^ℓ = 1 from congrArg Units.val hw)
    apply Units.ext
    change σ (w : R.L) = (w : R.L)^4
    rw [← hn, map_pow, show σ (j ζ) = j (γ ζ) from hconst ζ, four ζ hζ.pow_eq_one, map_pow, pow_right_comm]
  obtain ⟨h,he⟩ := rational_factor_of_expansion_root hp h5 R.q hζ R.coefficients
    (Units.mapEquiv σ.toMulEquiv) t hinner cycl (R.functions f).toMul R.c R.leading
    (Units.ext hfixed) root power
  refine ⟨R.functions.symm (Additive.ofMul h), ?_⟩
  apply R.functions.injective
  simp only [rationalConstant, map_add, map_nsmul, AddEquiv.apply_symm_apply]
  exact he

/-- Basic q-expansion inputs and the analytic step from a bounded formal
root to a root on some congruence cover. The root may require a new level. -/
structure ZeroPatternComparison (ℓ : ℕ) [Fact ℓ.Prime] (v : F →+ Y)
    (pat : F →+ (ℕ → ZMod ℓ)) where
  unitPart : F → PowerSeries ℤ_[ℓ]
  normalized : ∀ f, PowerSeries.constantCoeff (unitPart f) = 1
  pattern : ∀ f i, pat f (i+1) = PadicInt.toZMod (EulerRoot.exponents (unitPart f) i)
  congruence : ∀ f, Allowed v ℓ f → (∃ u : (PowerSeries ℤ_[ℓ])ˣ,
    PowerSeries.constantCoeff u.val = 1 ∧ u.val^ℓ = unitPart f) → Nonempty (CongruenceRoot ℓ v f)

theorem ZeroPatternComparison.detect {ℓ : ℕ} [Fact ℓ.Prime] {v : F →+ Y} {pat : F →+ (ℕ → ZMod ℓ)}
    (Z : ZeroPatternComparison ℓ v pat) (h5 : 5 ≤ ℓ) (f : F) (hf : Allowed v ℓ f)
    (zero : ∀ n > 0, pat f n = 0) : Splits v ℓ f := by
  obtain ⟨R⟩ := Z.congruence f hf (EulerRoot.padic_unit_root ℓ (Z.unitPart f) (Z.normalized f)
    (fun i ↦ (Z.pattern f i).symm.trans (zero _ (Nat.succ_pos i))))
  obtain ⟨h,he⟩ := R.model.factorization Fact.out h5 R.root R.power
  exact ⟨_, h, R.model.constantDiv R.model.c, he⟩

end OggCES.J0.LargePrime
