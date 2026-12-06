import OggCES.KummerGalois
import OggCES.LevelComparison
import OggCES.CyclotomicAction
import Mathlib.FieldTheory.Galois.Infinite

/-! # Pattern zero after extracting a root in a congruence field

In Lemma I, the analytic root theorem first supplies a root of the original
function in a possibly larger congruence field. The argument here takes
that root, descends it through the geometric group, then normalizes its
leading coefficient to descend it to the rational field.
-/

section

namespace OggCES.KummerGalois

private theorem fixed_unit_in_base {K E : Type*} [Field K] [Field E] [Algebra K E]
    [IsGalois K E] (x : Eˣ) (hx : ∀ g : Gal(E/K), g • x = x) :
    ∃ b : Kˣ, Units.map (algebraMap K E).toMonoidHom b = x := by
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x : E)).mpr
    (fun g ↦ congrArg Units.val (hx g))
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact x.ne_zero (hb.symm.trans (map_zero _))
  exact ⟨Units.mk0 b hb0, Units.ext hb⟩

private theorem base_map_injective {K E : Type*} [Field K] [Field E] [Algebra K E] :
    Function.Injective (Units.map (algebraMap K E).toMonoidHom) :=
  fun _ _ eqv ↦ Units.ext ((algebraMap K E).injective (congrArg Units.val eqv))

section Roots

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra E L] [IsGalois K E] [IsGalois E L]

/-- If f has a congruence root in L, normalization gives f = c h^ℓ in K.
Here c is the prescribed leading coefficient of f. The arithmetic action induces an inner
automorphism of the geometric Galois group as specified by `inner`. -/
theorem rational_factor_of_congruence_root {ℓ : ℕ} (hp : ℓ.Prime) (h5 : 5 ≤ ℓ)
    (lc : Eˣ →* Eˣ) (idem : ∀ u, lc (lc u) = lc u)
    (equivariance : ∀ (g : Gal(E/K)) u, lc (g • u) = g • lc u)
    (lcRoots : ∀ u : Eˣ, u^ℓ = 1 → lc u = u)
    (σ : Lˣ ≃* Lˣ) (t : Gal(L/E))
    (inner : ∀ (g : Gal(L/E)) u, σ (g • u) = (t*g*t⁻¹) • σ u)
    (geomRoots : ∀ (g : Gal(L/E)) (u : Lˣ), u^ℓ = 1 → g • u = u)
    (cycl : ∀ u : Lˣ, u^ℓ = 1 → σ u = u^4)
    (f c : Kˣ)
    (leading : lc (Units.map (algebraMap K E).toMonoidHom f) =
      Units.map (algebraMap K E).toMonoidHom c)
    (fixed : σ (Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f)) =
      Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f))
    (root : Lˣ) (hroot : root^ℓ =
      Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f)) :
    ∃ h : Kˣ, f = c * h ^ ℓ := by
  let i := Units.map (algebraMap K E).toMonoidHom
  let j := Units.map (algebraMap E L).toMonoidHom
  have base_fixed (g : Gal(L/E)) (a : Eˣ) : g • j a = j a := Units.ext (g.commutes _)
  have hgeom : ∀ g : Gal(L/E), g • root = root := by
    apply fixed_root_of_inner_cyclotomic_action ℓ 3
      ((Nat.coprime_primes Nat.prime_three hp).2 (by omega)) root
      (fun g ↦ hroot ▸ base_fixed g (i f)) geomRoots σ t inner cycl
    exact ⟨1, fun _ ↦ smul_one _, by simpa [hroot] using fixed⟩
  obtain ⟨y, hy⟩ := fixed_unit_in_base root hgeom
  have hyp : y^ℓ = i f := by
    apply base_map_injective (K := E) (E := L)
    rw [map_pow, hy]
    exact hroot
  let h := y / lc y
  have hlc : lc h = 1 := by simp [h, idem]
  have heq : h ^ ℓ = i (f/c) := by
    rw [map_div]
    change (y / lc y) ^ ℓ = _
    rw [div_pow, ← map_pow, hyp, leading]
  have fixed_h (g : Gal(E/K)) : g • h = h := by
    refine normalized_root_unique lc ℓ lcRoots ?_ hlc ?_
    · rw [equivariance, hlc, smul_one]
    · rw [← smul_pow', heq]
      exact Units.ext (g.commutes _)
  obtain ⟨k, hk⟩ := fixed_unit_in_base h fixed_h
  refine ⟨k, ?_⟩
  have division : k ^ ℓ = f / c := by
    apply base_map_injective (K := K) (E := E)
    rw [map_pow, hk]
    exact heq
  simp [division]

/-- Supply the congruence root at the chosen level and Laurent expansions at
the rational cusp. A rational leading coefficient then suffices for the
zero-pattern conclusion, including the constant's membership in ℚˣ.
The splitting of roots of unity in E follows from a primitive root in C. -/
theorem rational_factor_of_expansion_root {C : Type*} [Field C] [Algebra C E]
    [Algebra ℚ C] [Algebra ℚ K] [Algebra ℚ E] [IsScalarTower ℚ C E] [IsScalarTower ℚ K E]
    {ℓ : ℕ} (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) (q : E →ₐ[C] LaurentSeries C)
    {ζ : C} (hζ : IsPrimitiveRoot ζ ℓ)
    (act : ∀ g : Gal(E/K), ∃ τ : C ≃+* C,
      (∀ c, g (algebraMap C E c) = algebraMap C E (τ c)) ∧
      ∀ f i, (q (g f)).coeff i = τ ((q f).coeff i))
    (σ : Lˣ ≃* Lˣ) (t : Gal(L/E))
    (inner : ∀ (g : Gal(L/E)) u, σ (g • u) = (t*g*t⁻¹) • σ u)
    (cycl : ∀ u : Lˣ, u^ℓ = 1 → σ u = u^4)
    (f : Kˣ) (c : ℚˣ)
    (leading : (q (algebraMap K E (f : K))).leadingCoeff = algebraMap ℚ C (c : ℚ))
    (fixed : σ (Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f)) =
      Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f))
    (root : Lˣ) (hroot : root^ℓ =
      Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap K E).toMonoidHom f)) :
    ∃ h : Kˣ, f = Units.map (algebraMap ℚ K).toMonoidHom c * h ^ ℓ := by
  let _ : NeZero ℓ := ⟨hp.ne_zero⟩
  refine rational_factor_of_congruence_root hp h5 (expansionLC q) (expansionLC_idempotent q)
    ?_ (expansionLC_fixes_roots q ℓ hζ) σ t inner ?_ cycl f _ ?_ fixed root hroot
  · intro g u
    obtain ⟨τ, hc, hq⟩ := act g
    exact expansionLC_equivariant q g.toRingEquiv τ hc hq u
  · intro g u hu
    have hη := (hζ.map_of_injective (algebraMap C E).injective).map_of_injective
      (algebraMap E L).injective
    obtain ⟨j, _, hj⟩ := hη.eq_pow_of_pow_eq_one (show (u : L)^ℓ = 1 from congrArg Units.val hu)
    apply Units.ext
    change g (u : L) = (u : L)
    rw [← hj, ← map_pow, g.commutes]
  · apply Units.ext
    change algebraMap C E (q (algebraMap K E (f : K))).leadingCoeff =
      algebraMap K E (algebraMap ℚ K (c : ℚ))
    rw [leading, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- A rational constant times an ℓ-th power supplies the splitting required
by the level induction as soon as constants have zero open divisor. -/
theorem splits_of_rational_factor {K Y : Type*} [Field K] [Algebra ℚ K] [AddCommGroup Y]
    (v : Additive Kˣ →+ Y) (constants : ∀ c : ℚˣ,
      v (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom c)) = 0)
    (ℓ : ℕ) (f : Kˣ) (hf : ∃ (c : ℚˣ) (h : Kˣ),
      f = Units.map (algebraMap ℚ K).toMonoidHom c * h^ℓ) :
    J0.LargePrime.Splits v ℓ (Additive.ofMul f) := by
  obtain ⟨c,h,he⟩ := hf
  exact ⟨_, Additive.ofMul h, constants c, congrArg Additive.ofMul he⟩

end Roots

end OggCES.KummerGalois
