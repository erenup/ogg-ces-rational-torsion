/-
SPDX-License-Identifier: Apache-2.0
-/
import OggCES.KummerObstruction
import OggCES.DescentCharacters

/-!
# A rational lower-level representative in a tower of fields

This is the field-theoretic passage in Steps 1–5 of Lemma D. The geometric
extension is `L/E`, and the arithmetic coefficient extension is `E/K`.
The translation quotient is the upper-level root supplied by the analytic
argument. The reciprocity lifts and their actions on constants and
characters of the geometric subgroup are recorded explicitly.
-/

section
noncomputable section

namespace OggCES.KummerGalois

/-- Reciprocity acting by inner conjugation and by the `s`th power on roots
of unity makes the ratio of a transformed Kummer root to its `s`th power fixed. -/
private theorem fixed_ratio {G A : Type*} [Group G] [CommGroup A] [MulDistribMulAction G A]
    (n s : ℕ) (σ : A ≃* A) (t : G)
    (inner : ∀ (g : G) a, σ (g • a) = (t*g*t⁻¹) • σ a)
    (geomRoots : ∀ (g : G) (ζ : A), ζ^n = 1 → g • ζ = ζ)
    (cycl : ∀ ζ : A, ζ^n = 1 → σ ζ = ζ^s)
    (y : A) (fixedPow : ∀ g : G, g • y^n = y^n) :
    ∀ g : G, g • (σ y / y^s) = σ y / y^s := by
  let χ := rootCharacter n y fixedPow geomRoots
  have hχ (g : G) : χ g ^ n = 1 := by
    change ((g • y) / y) ^ n = 1
    rw [div_pow, ← smul_pow', fixedPow, div_self']
  intro g
  have heq : g • σ y / σ y = ((g • y) / y)^s := by
    calc
      _ = σ (χ (t⁻¹*g*t)) := by
        change _ = σ (((t⁻¹*g*t) • y) / y)
        rw [map_div, inner]
        simp [mul_assoc]
      _ = (χ g)^s := by rw [cycl _ (hχ _)]; simp
      _ = _ := rfl
  rw [smul_div', smul_pow']
  rw [div_pow] at heq
  exact div_eq_div_iff_div_eq_div.mp heq

section Tower

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
  [Algebra K L] [IsScalarTower K E L] [IsGalois K E] [FiniteDimensional K E]
  [IsGalois E L] [FiniteDimensional E L]

omit [IsGalois E L] [FiniteDimensional E L] in
private theorem geom_fixed_class_of_translation {ℓ : ℕ} (H : Subgroup Gal(L/E))
    (T : Gal(L/E)) (gen : Subgroup.closure (insert T (H : Set Gal(L/E))) = ⊤)
    (x : Lˣ) (hH : ∀ g ∈ H, g • x = x) (hT : ∃ y : Lˣ, T • x / x = y^ℓ) :
    ∀ g : Gal(L/E), ∃ y : Lˣ, g • x / x = y^ℓ := by
  let ξ : Units.ModPow L ℓ := x
  have allFix : ⊤ ≤ MulAction.stabilizer Gal(L/E) ξ := by
    rw [← gen, Subgroup.closure_le]
    rintro g (rfl | hg)
    · obtain ⟨y, hy⟩ := hT
      exact Units.ModPow.mk_eq_mk_iff.mpr ⟨y, by
        change g • x = x * y ^ ℓ
        rw [← hy, mul_comm, div_mul_cancel]⟩
    · change (↑(g • x) : Units.ModPow L ℓ) = ↑x
      rw [hH g hg]
  intro g
  have eqv : (↑(g • x) : Units.ModPow L ℓ) = ↑x := allFix (Subgroup.mem_top g)
  obtain ⟨y, hy⟩ := Units.ModPow.mk_eq_mk_iff.mp eqv
  exact ⟨y, by rw [hy, mul_div_cancel_left]⟩

private theorem units_fixed_in_base (v : Lˣ) (fix : ∀ g : Gal(L/E), g • v = v) :
    ∃ u : Eˣ, Units.map (algebraMap E L).toMonoidHom u = v := by
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := E) (v : L)).mpr
    (fun g => congrArg Units.val (fix g))
  have hz0 : z ≠ 0 := fun h => v.ne_zero (hz.symm.trans (h ▸ map_zero _))
  exact ⟨Units.mk0 z hz0, Units.ext hz⟩

omit [Algebra K L] [IsScalarTower K E L] [IsGalois K E] [FiniteDimensional K E] in
theorem scalar_on_kernel {ℓ : ℕ} (σ : Gal(E/K)) (s : Lˣ ≃* Lˣ)
    (cov : ∀ u : Eˣ, s (Units.map (algebraMap E L).toMonoidHom u) =
      Units.map (algebraMap E L).toMonoidHom (σ • u))
    (t : Gal(L/E)) (inner : ∀ (g : Gal(L/E)) a, s (g • a) = (t*g*t⁻¹) • s a)
    (geomRoots : ∀ (g : Gal(L/E)) (ζ : Lˣ), ζ^ℓ = 1 → g • ζ = ζ)
    (cycl : ∀ ζ : Lˣ, ζ^ℓ = 1 → s ζ = ζ^4)
    (w : Units.ModPow E ℓ) (hw : Units.ModPow.map (algebraMap E L).toMonoidHom ℓ w = 1) :
    σ • w = w^4 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨y, hy⟩ := Units.ModPow.mk_eq_one_iff.mp hw
  let i := Units.map (algebraMap E L).toMonoidHom
  change i u = y^ℓ at hy
  have hpow (g : Gal(L/E)) : g • y^ℓ = y^ℓ := by
    rw [← hy]
    exact Units.ext (g.commutes _)
  obtain ⟨v, hv⟩ := units_fixed_in_base (s y / y^4)
    (fixed_ratio ℓ 4 s t inner geomRoots cycl y hpow)
  change (↑(σ • u) : Units.ModPow E ℓ) = ↑(u^4)
  apply Units.ModPow.mk_eq_mk_iff.mpr
  refine ⟨v, Units.ext ((algebraMap E L).injective ?_)⟩
  change ((i (σ • u) : Lˣ) : L) = ((i (u^4 * v^ℓ) : Lˣ) : L)
  congr 1
  rw [← cov, map_mul, map_pow, map_pow, hv, hy, map_pow, div_pow]
  group
  rw [mul_comm, div_mul_cancel]

omit [Algebra K L] [IsScalarTower K E L] [IsGalois K E] [FiniteDimensional K E]
  [IsGalois E L] [FiniteDimensional E L] in
theorem kernel_fixes_fiber {ℓ : ℕ} (H : Subgroup Gal(L/E))
    (injective : Function.Injective
      (Units.ModPow.map (algebraMap E (IntermediateField.fixedField H)).toMonoidHom ℓ))
    (x : Lˣ) (fixH : ∀ g ∈ H, g • x = x)
    (σ : Gal(E/K)) (s : Lˣ ≃* Lˣ) (sx : s x = x)
    (cov : ∀ u : Eˣ, s (Units.map (algebraMap E L).toMonoidHom u) =
      Units.map (algebraMap E L).toMonoidHom (σ • u))
    (commutes : ∀ g ∈ H, ∀ a : Lˣ, s (g • a) = g • s a)
    (cycl : ∀ ζ : Lˣ, ζ^ℓ = 1 → s ζ = ζ)
    (a : Units.ModPow E ℓ) (ha : Units.ModPow.map (algebraMap E L).toMonoidHom ℓ a = ↑x) :
    σ • a = a := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, hy⟩ := Units.ModPow.mk_eq_mk_iff.mp ha
  let i := Units.map (algebraMap E L).toMonoidHom
  change i u = x * y^ℓ at hy
  have hv (g : Gal(L/E)) (hg : g ∈ H) : g • (s y / y) = s y / y := by
    have hr : y^ℓ = i u / x := by rw [hy, mul_div_cancel_left]
    have hbase : g • i u = i u := Units.ext (g.commutes _)
    have hpow : ((g • y) / y)^ℓ = 1 := by
      rw [div_pow, ← smul_pow', hr, smul_div', hbase, fixH g hg, div_self']
    have h := cycl _ hpow
    rw [map_div, commutes g hg] at h
    rw [smul_div']
    exact div_eq_div_iff_div_eq_div.mp h
  let B := IntermediateField.fixedField H
  let z := s y / y
  have hz : (z : L) ∈ B := (IntermediateField.mem_fixedField_iff H _).mpr
    (fun g hg => congrArg Units.val (hv g hg))
  let w : Bˣ := Units.mk0 ⟨z,hz⟩ (fun h => z.ne_zero (congrArg Subtype.val h))
  apply injective
  change (↑(Units.map (algebraMap E B).toMonoidHom (σ • u)) : Units.ModPow B ℓ) =
    ↑(Units.map (algebraMap E B).toMonoidHom u)
  apply Units.ModPow.mk_eq_mk_iff.mpr
  refine ⟨w, Units.ext (Subtype.ext ?_)⟩
  change ((i (σ • u) : Lˣ) : L) = (((i u * z^ℓ : Lˣ)) : L)
  congr 1
  rw [← cov, hy, map_mul, sx, map_pow]
  dsimp [z]
  rw [div_pow, mul_assoc, mul_comm (y^ℓ), div_mul_cancel]

/-- A supported upper-level class descends to a rational lower representative.
The geometric group is generated by the subgroup fixing `x` and a translation
whose ratio on `x` is an ℓth power. Arithmetic lifts preserve `x` and cover
the action on `E`. A distinguished lift acts by inner conjugation and
fourth powers on roots of unity. The kernel of the abelian reciprocity
quotient centralizes the subgroup and fixes those roots. Detection of torsion
characters by restriction gives injectivity on classes in the fixed field.

The two Laurent expansions need agree only on leading coefficients. The
leading coefficient of `x` is assumed to have an ℓth root in their common
coefficient field. This includes the normalization to leading coefficient one. -/
theorem supported_class_descends {C U : Type*} [Field C] [CommGroup U]
    [Algebra C E] [Algebra C L] [IsScalarTower C E L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) {ζ : C} (hζ : IsPrimitiveRoot ζ ℓ)
    (H : Subgroup Gal(L/E)) (T : Gal(L/E))
    (gen : Subgroup.closure (insert T (H : Set Gal(L/E))) = ⊤)
    (detect : ∀ χ : Gal(L/E) →* Lˣ, (∀ q, χ q ^ ℓ = 1) → (∀ q ∈ H, χ q = 1) → χ = 1)
    (x : Lˣ) (fixH : ∀ g ∈ H, g • x = x) (translation : ∃ y : Lˣ, T • x / x = y^ℓ)
    (lift : Gal(E/K) → (Lˣ ≃* Lˣ))
    (cov : ∀ (g : Gal(E/K)) u, lift g (Units.map (algebraMap E L).toMonoidHom u) =
      Units.map (algebraMap E L).toMonoidHom (g • u))
    (fixX : ∀ g, lift g x = x)
    (σ : Gal(E/K)) (t : Gal(L/E))
    (inner : ∀ (g : Gal(L/E)) a, lift σ (g • a) = (t*g*t⁻¹) • lift σ a)
    (cycl : ∀ z : Lˣ, z^ℓ = 1 → lift σ z = z^4)
    (ε : Gal(E/K) →* U)
    (kerCommutes : ∀ k, ε k = 1 → ∀ g ∈ H, ∀ a : Lˣ, lift k (g • a) = g • lift k a)
    (kerCycl : ∀ k, ε k = 1 → ∀ z : Lˣ, z^ℓ = 1 → lift k z = z)
    (qE : E →ₐ[C] LaurentSeries C) (qL : L →ₐ[C] LaurentSeries C)
    (leading : ∀ u : Eˣ, (qL (algebraMap E L (u : E))).leadingCoeff = (qE (u : E)).leadingCoeff)
    (leadingRoot : ∃ c : Cˣ, (qL (x : L)).leadingCoeff = (c : C)^ℓ)
    (coeffAction : ∀ g : Gal(E/K), ∃ τ : C ≃+* C,
      (∀ c, g (algebraMap C E c) = algebraMap C E (τ c)) ∧
      ∀ f j, (qE (g f)).coeff j = τ ((qE f).coeff j)) :
    ∃ g : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom g * h^ℓ := by
  let _ : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let i := Units.map (algebraMap E L).toMonoidHom
  let φ := Units.ModPow.map (algebraMap E L).toMonoidHom ℓ
  have geomRoots (g : Gal(L/E)) (z : Lˣ) (hz : z^ℓ = 1) : g • z = z := by
    have hη := (hζ.map_of_injective (algebraMap C E).injective).map_of_injective
      (algebraMap E L).injective
    obtain ⟨j, _, hj⟩ := hη.eq_pow_of_pow_eq_one (show (z : L)^ℓ = 1 from congrArg Units.val hz)
    apply Units.ext
    change g (z : L) = (z : L)
    rw [← hj, ← map_pow, g.commutes]
  obtain ⟨v, y, hgeom⟩ := large_prime_class_descends hℓ h5 (lift σ) t inner geomRoots cycl x
    (geom_fixed_class_of_translation H T gen x fixH translation)
    ⟨1, by rw [fixX, div_self', one_pow]⟩
  have fiber : ∃ a, φ a = (x : Units.ModPow L ℓ) :=
    ⟨(v : Units.ModPow E ℓ), (Units.ModPow.mk_eq_mk_iff.mpr ⟨y, hgeom⟩).symm⟩
  have stable (k : Gal(E/K)) (a : Units.ModPow E ℓ) (ha : φ a = ↑x) : φ (k • a) = ↑x := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff.mp ha
    apply Units.ModPow.mk_eq_mk_iff.mpr
    refine ⟨lift k w, ?_⟩
    change i (k • u) = x * (lift k w)^ℓ
    rw [← cov, hw, map_mul, fixX, map_pow]
  have inj := fixedField_powerClass_injective_of_characters ℓ H detect geomRoots
  have norm (u : Eˣ) (hu : φ (u : Units.ModPow E ℓ) = ↑x) :
      ∃ z : Eˣ, expansionLC qE u = z^ℓ := by
    obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff.mp hu
    obtain ⟨c, hc⟩ := leadingRoot
    let d : Cˣ := Units.mk0 (qL (w : L)).leadingCoeff
      (HahnSeries.leadingCoeff_ne_zero.mpr ((map_ne_zero qL).mpr w.ne_zero))
    refine ⟨Units.map (algebraMap C E).toMonoidHom (c*d), Units.ext ?_⟩
    change algebraMap C E (qE (u : E)).leadingCoeff = (algebraMap C E ((c : C) * (d : C)))^ℓ
    rw [← map_pow, ← leading]
    apply congrArg (algebraMap C E)
    change (qL ((i u : Lˣ) : L)).leadingCoeff = _
    change i u = x*w^ℓ at hw
    rw [hw]
    have hlead (n : ℕ) : ((qL (w : L))^n).leadingCoeff = (qL (w : L)).leadingCoeff^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]
    simp [d, HahnSeries.leadingCoeff_mul, hlead, hc, mul_pow]
  obtain ⟨g,hg⟩ := base_class_in_fiber ℓ 3
    ((Nat.coprime_primes Nat.prime_three hℓ).2 (by omega)) φ (x : Units.ModPow L ℓ)
    fiber σ stable (scalar_on_kernel σ (lift σ) (cov σ) t inner geomRoots cycl)
    ε (fun k hk => kernel_fixes_fiber H inj x fixH k (lift k) (fixX k) (cov k)
      (kerCommutes k hk) (kerCycl k hk))
    (expansionLC qE) (expansionLC_idempotent qE) (fun k u => by
      obtain ⟨τ, hconst, hcoeff⟩ := coeffAction k
      exact expansionLC_equivariant qE k.toRingEquiv τ hconst hcoeff u)
    (expansionLC_fixes_roots qE ℓ hζ) norm
  obtain ⟨h, hh⟩ := Units.ModPow.mk_eq_mk_iff.mp hg.symm
  refine ⟨g, h, ?_⟩
  change x = i (Units.map (algebraMap K E).toMonoidHom g) * h^ℓ at hh
  have eqv : i (Units.map (algebraMap K E).toMonoidHom g) = Units.map (algebraMap K L).toMonoidHom g :=
    Units.ext (IsScalarTower.algebraMap_apply K E L (g : K)).symm
  rwa [eqv] at hh

end Tower

open Matrix CongruenceSubgroup
open scoped MatrixGroups

/-- Translation as a member of the lower congruence subgroup. -/
def gammaZeroTranslation (M : ℕ) : Gamma0 M := ⟨ModularGroup.T, by rw [Gamma0_mem]; simp [ModularGroup.T]⟩

theorem quotient_generated {Q : Type*} [Group Q] {M r : ℕ} (hr : r.Prime)
    (ρ : Gamma0 M →* Q) (hsurj : Function.Surjective ρ)
    (H : Subgroup Q) (hH : ∀ g : Gamma0 M, (g.1 0 1 : ZMod r) = 0 → ρ g ∈ H) :
    Subgroup.closure (insert (ρ (gammaZeroTranslation M)) (H : Set Q)) = ⊤ := by
  let D := Subgroup.closure (insert (ρ (gammaZeroTranslation M)) (H : Set Q))
  have hlow : Gamma0 M ≤ (D.comap ρ).map (Gamma0 M).subtype := by
    conv_lhs => rw [← J0.gamma0_generated_by_translation M r hr]
    rw [Subgroup.closure_le]
    rintro g (rfl | hg)
    · exact ⟨gammaZeroTranslation M, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
    · exact ⟨⟨g,hg.1⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ (hH _ hg.2)), rfl⟩
  apply top_unique
  intro q _
  obtain ⟨g, rfl⟩ := hsurj q
  obtain ⟨v, hv, eqv⟩ := hlow g.property
  have hvg : v = g := Subtype.ext eqv
  exact hvg ▸ hv

/-- A finite Galois cover for one supported function. The rational lower
field is `K`, its coefficient extension is `E`, and `x` belongs to the
upper field `L`. The cover and its finite coefficient fields may depend on `x`. -/
structure SupportedCover (ℓ : ℕ) where
  K : Type
  E : Type
  L : Type
  C : Type
  U : Type
  [fieldK : Field K]
  [fieldE : Field E]
  [fieldL : Field L]
  [fieldC : Field C]
  [commGroupU : CommGroup U]
  [algKE : Algebra K E]
  [algEL : Algebra E L]
  [algKL : Algebra K L]
  [towerKEL : IsScalarTower K E L]
  [galoisKE : IsGalois K E]
  [finiteKE : FiniteDimensional K E]
  [galoisEL : IsGalois E L]
  [finiteEL : FiniteDimensional E L]
  [algCE : Algebra C E]
  [algCL : Algebra C L]
  [towerCEL : IsScalarTower C E L]
  ζ : C
  primitive : IsPrimitiveRoot ζ ℓ
  H : Subgroup Gal(L/E)
  M : ℕ
  r : ℕ
  level_pos : 0 < M
  prime : r.Prime
  quotient : Gamma0 M →* Gal(L/E)
  surjective : Function.Surjective quotient
  descent_in_H : ∀ g : Gamma0 M, (g.1 0 1 : ZMod r) = 0 → quotient g ∈ H
  x : Lˣ
  fixH : ∀ g ∈ H, g • x = x
  translation : ∃ y : Lˣ, quotient (gammaZeroTranslation M) • x / x = y^ℓ
  lift : Gal(E/K) → (Lˣ ≃* Lˣ)
  cov : ∀ (g : Gal(E/K)) u, lift g (Units.map (algebraMap E L).toMonoidHom u) =
    Units.map (algebraMap E L).toMonoidHom (g • u)
  fixX : ∀ g, lift g x = x
  σ : Gal(E/K)
  t : Gal(L/E)
  inner : ∀ (g : Gal(L/E)) a, lift σ (g • a) = (t*g*t⁻¹) • lift σ a
  cycl : ∀ z : Lˣ, z^ℓ = 1 → lift σ z = z^4
  ε : Gal(E/K) →* U
  kerCommutes : ∀ k, ε k = 1 → ∀ g ∈ H, ∀ a : Lˣ, lift k (g • a) = g • lift k a
  kerCycl : ∀ k, ε k = 1 → ∀ z : Lˣ, z^ℓ = 1 → lift k z = z
  qE : E →ₐ[C] LaurentSeries C
  qL : L →ₐ[C] LaurentSeries C
  leading : ∀ u : Eˣ, (qL (algebraMap E L (u : E))).leadingCoeff = (qE (u : E)).leadingCoeff
  leadingRoot : ∃ c : Cˣ, (qL (x : L)).leadingCoeff = (c : C)^ℓ
  coeffAction : ∀ g : Gal(E/K), ∃ τ : C ≃+* C,
    (∀ c, g (algebraMap C E c) = algebraMap C E (τ c)) ∧
    ∀ f j, (qE (g f)).coeff j = τ ((qE f).coeff j)

attribute [instance] SupportedCover.fieldK SupportedCover.fieldE SupportedCover.fieldL
  SupportedCover.fieldC SupportedCover.commGroupU SupportedCover.algKE SupportedCover.algEL
  SupportedCover.algKL SupportedCover.towerKEL SupportedCover.galoisKE SupportedCover.finiteKE
  SupportedCover.galoisEL SupportedCover.finiteEL SupportedCover.algCE SupportedCover.algCL
  SupportedCover.towerCEL

namespace SupportedCover

variable {ℓ : ℕ} (s : SupportedCover ℓ)

/-- The inclusion of rational lower functions into the upper field. -/
abbrev incl : s.Kˣ →* s.Lˣ := Units.map (algebraMap s.K s.L).toMonoidHom

/-- The translation in the finite geometric quotient. -/
abbrev T : Gal(s.L/s.E) := s.quotient (gammaZeroTranslation s.M)

theorem generated : Subgroup.closure (insert s.T (s.H : Set Gal(s.L/s.E))) = ⊤ :=
  quotient_generated s.prime s.quotient s.surjective s.H s.descent_in_H

theorem detect_characters (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) (χ : Gal(s.L/s.E) →* s.Lˣ)
    (torsion : ∀ q, χ q ^ ℓ = 1) (hH : ∀ q ∈ s.H, χ q = 1) : χ = 1 := by
  have h := J0.character_trivial_on_descent_subgroup s.level_pos s.prime hp h5
    (χ.comp s.quotient) (fun g => torsion (s.quotient g))
    (fun g hg => hH _ (s.descent_in_H g hg))
  apply MonoidHom.ext
  intro q
  obtain ⟨g, rfl⟩ := s.surjective q
  exact DFunLike.congr_fun h g

/-- Obtain a lower rational representative of this supported upper power class. -/
theorem lower (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    ∃ g : s.Kˣ, ∃ h : s.Lˣ, s.x = s.incl g * h^ℓ :=
  supported_class_descends hp h5 s.primitive s.H s.T s.generated (s.detect_characters hp h5) s.x
    s.fixH s.translation s.lift s.cov s.fixX s.σ s.t s.inner s.cycl s.ε s.kerCommutes
    s.kerCycl s.qE s.qL s.leading s.leadingRoot s.coeffAction

/-- The quotient by the lower representative has an explicit upper-field root. -/
theorem quotient_root (hp : ℓ.Prime) (h5 : 5 ≤ ℓ) :
    ∃ g : s.Kˣ, ∃ h : s.Lˣ, h^ℓ = s.x / s.incl g := by
  obtain ⟨g, h, eqv⟩ := s.lower hp h5
  exact ⟨g, h, by rw [eqv, mul_div_cancel_left]⟩

end SupportedCover

end OggCES.KummerGalois

#print axioms OggCES.KummerGalois.supported_class_descends
#print axioms OggCES.KummerGalois.SupportedCover.lower
#print axioms OggCES.KummerGalois.SupportedCover.quotient_root
