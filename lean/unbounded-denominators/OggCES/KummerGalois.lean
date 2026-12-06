module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic

/-!
# Kummer characters and descent of a representative

These are the algebraic arguments of Lemma `congclass` and Step 5 of Lemma D in
the section on primes ℓ ≥ 5. The finite-level modular function fields and the
reciprocity action on them are geometric inputs.
-/

@[expose] public section

namespace OggCES.KummerGalois

section Character

variable {Q A : Type*} [Group Q] [CommGroup A] [MulDistribMulAction Q A]

/-- The character attached to an `n`-th root of a fixed element. The geometric
group fixes the roots of unity in the constant field. -/
def rootCharacter (n : ℕ) (x : A) (hpow : ∀ q : Q, q • x ^ n = x ^ n)
    (hmu : ∀ (q : Q) (ζ : A), ζ ^ n = 1 → q • ζ = ζ) : Q →* A where
  toFun q := (q • x) / x
  map_one' := by simp
  map_mul' q r := by
    have hr : ((r • x) / x) ^ n = 1 := by
      rw [div_pow, ← smul_pow', hpow, div_self']
    have h := hmu q _ hr
    rw [smul_div', ← mul_smul] at h
    apply div_eq_iff_eq_mul.mp at h
    rw [h]
    simp [div_eq_mul_inv, mul_left_comm, mul_comm]

/-- If the geometric action is normalized by an arithmetic automorphism acting
by inner conjugacy, and its action on roots of unity is a power with
`gcd(b,n)=1`, a fixed Kummer class of `x^n` forces `x` itself to be fixed.
For ℓ ≥ 5 one takes the cyclotomic action on μℓ to be the fourth power. -/
theorem fixed_root_of_inner_action_at_root (n b : ℕ) (cop : b.Coprime n)
    (x : A) (hpow : ∀ q : Q, q • x ^ n = x ^ n)
    (hmu : ∀ (q : Q) (ζ : A), ζ ^ n = 1 → q • ζ = ζ)
    (σ : A ≃* A) (t : Q) (hconj : ∀ q : Q,
      σ (q • x) = (t * q * t⁻¹) • σ x)
    (hcycl : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ (b+1))
    (hclass : ∃ u : A, (∀ q : Q, q • u = u) ∧ σ (x ^ n) = x ^ n * u ^ n) :
    ∀ q : Q, q • x = x := by
  obtain ⟨u, hu, he⟩ := hclass
  let ζ := σ x / (x * u)
  have hz : ζ ^ n = 1 := by
    simp only [ζ, div_pow, mul_pow, ← map_pow, he, div_self']
  have hx : σ x = ζ * (x * u) := (div_mul_cancel _ _).symm
  let χ := rootCharacter n x hpow hmu
  have hv (q : Q) : q • σ x / σ x = χ q := by
    rw [hx, smul_mul', smul_mul', hmu q ζ hz, hu q]
    change _ = (q • x) / x
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  intro q
  have hn : χ q ^ n = 1 := by
    change ((q • x) / x) ^ n = 1
    rw [div_pow, ← smul_pow', hpow, div_self']
  have hfix : σ (χ q) = χ q := by
    calc
      σ (χ q) = (t * q * t⁻¹) • σ x / σ x := by
        change σ ((q • x) / x) = _
        rw [map_div, hconj]
      _ = χ (t * q * t⁻¹) := hv _
      _ = χ q := by simp
  have hb : χ q ^ b = 1 := by
    have h : χ q ^ b * χ q = 1 * χ q := by
      rw [← pow_succ, ← hcycl _ hn, hfix, one_mul]
    exact mul_right_cancel h
  have htriv := (pow_eq_one_iff_of_coprime cop).1 ⟨hb, hn⟩
  exact div_eq_one.mp htriv

theorem fixed_root_of_inner_cyclotomic_action (n b : ℕ) (cop : b.Coprime n)
    (x : A) (hpow : ∀ q : Q, q • x ^ n = x ^ n)
    (hmu : ∀ (q : Q) (ζ : A), ζ ^ n = 1 → q • ζ = ζ)
    (σ : A ≃* A) (t : Q) (hconj : ∀ (q : Q) (a : A),
      σ (q • a) = (t * q * t⁻¹) • σ a)
    (hcycl : ∀ ζ : A, ζ ^ n = 1 → σ ζ = ζ ^ (b+1))
    (hclass : ∃ u : A, (∀ q : Q, q • u = u) ∧ σ (x ^ n) = x ^ n * u ^ n) :
    ∀ q : Q, q • x = x :=
  fixed_root_of_inner_action_at_root n b cop x hpow hmu σ t (fun q ↦ hconj q x) hcycl hclass

end Character


section FixedLift

variable {G A B C U : Type*} [Group G] [CommGroup A] [CommGroup B] [CommGroup C]
  [CommGroup U] [MulDistribMulAction G A]

private theorem pow_bezout_root {n b : ℕ} (cop : b.Coprime n) (u : A) (hu : u ^ n = 1) :
    (u ^ n.gcdB b) ^ b = u := by
  have key := congrArg (u ^ ·) (n.gcd_eq_gcd_ab b)
  rwa [zpow_add, zpow_mul, zpow_mul', zpow_natCast, zpow_natCast, zpow_natCast,
    cop.symm.gcd_eq_one, pow_one, hu, one_zpow, one_mul, eq_comm] at key

/-- A stable fiber on which the distinguished automorphism acts with
linear part `w ↦ w^(b+1)` has exactly one fixed point when `gcd(b,n)=1`
and the kernel is killed by `n`. This gives the lift in Lemma D, Step 4(i). -/
theorem unique_fixed_lift (n b : ℕ) (cop : b.Coprime n) (φ : A →* B)
    (x : B) (nonempty : ∃ a, φ a = x) (σ : G)
    (stable : ∀ a, φ a = x → φ (σ • a) = x)
    (torsion : ∀ w, φ w = 1 → w ^ n = 1)
    (scalar : ∀ w, φ w = 1 → σ • w = w ^ (b+1)) :
    ∃! a : A, φ a = x ∧ σ • a = a := by
  obtain ⟨a, ha⟩ := nonempty
  let c := a / (σ • a)
  have hc : φ c = 1 := by simp only [c, map_div, stable a ha, ha, div_self']
  let w := c ^ n.gcdB b
  have hw : φ w = 1 := by simp [w, hc]
  have hwb : w ^ b = c := pow_bezout_root cop c (torsion c hc)
  have hw' : φ (a * w) = x := by simp [ha, hw]
  have hf : σ • (a * w) = a * w := by
    rw [smul_mul', scalar w hw, pow_succ, hwb]
    simp [c, div_eq_mul_inv, mul_assoc, mul_left_comm]
  refine ⟨a * w, ⟨hw', hf⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  let v := z / (a * w)
  have hv : φ v = 1 := by simp only [v, map_div, hw', hz, div_self']
  have hb : v ^ b = 1 := by
    apply mul_right_cancel (b := v)
    calc
      v ^ b * v = σ • v := by rw [scalar v hv, pow_succ]
      _ = 1 * v := by simp only [v, smul_div', hz', hf, one_mul]
  exact div_eq_one.mp ((pow_eq_one_iff_of_coprime cop).1 ⟨hb, torsion v hv⟩)

/-- In Step 4(iii), the action on the fiber factors through an abelian
cyclotomic group. Its elements therefore preserve the unique fixed lift. -/
theorem unique_galois_fixed_lift (n b : ℕ) (cop : b.Coprime n) (φ : A →* B)
    (x : B) (nonempty : ∃ a, φ a = x) (σ : G)
    (stable : ∀ (g : G) a, φ a = x → φ (g • a) = x)
    (torsion : ∀ w, φ w = 1 → w ^ n = 1)
    (scalar : ∀ w, φ w = 1 → σ • w = w ^ (b+1))
    (ε : G →* U) (ker_trivial : ∀ k, ε k = 1 → ∀ a, φ a = x → k • a = a) :
    ∃! a : A, φ a = x ∧ ∀ g : G, g • a = a := by
  obtain ⟨a, ⟨ha, hs⟩, uniq⟩ := unique_fixed_lift n b cop φ x nonempty σ
    (stable σ) torsion scalar
  refine ⟨a, ⟨ha, fun g ↦ uniq (g • a) ⟨stable g a ha, ?_⟩⟩, ?_⟩
  · let k := (g * σ)⁻¹ * (σ * g)
    have hk : ε k = 1 := by
      change ε ((g * σ)⁻¹ * (σ * g)) = 1
      rw [map_mul, map_inv, map_mul, map_mul, mul_comm (ε σ) (ε g), inv_mul_cancel]
    have hword : σ * g = g * σ * k := (mul_inv_cancel_left _ _).symm
    rw [← mul_smul, hword, mul_smul, ker_trivial k hk a ha, mul_smul, hs]
  · rintro z ⟨hz, hall⟩
    exact uniq z ⟨hz, hall σ⟩

/-- The restriction to the smaller field detects a displacement in the fiber
when its restriction on the kernel is injective (Step 4(ii)). -/
theorem fixed_of_fixed_restriction (φ : A →* B) (res : A →* C)
    (detect : ∀ w, φ w = 1 → res w = 1 → w = 1) (g : G) (a : A)
    (hφ : φ (g • a) = φ a) (hr : res (g • a) = res a) : g • a = a := by
  apply div_eq_one.mp
  apply detect
  · rw [map_div, hφ, div_self']
  · rw [map_div, hr, div_self']

/-- If a class in the larger space already has a fixed representative `y`,
and the action fixes the kernel of `ψ`, it fixes its entire fiber over `ψ y`.
Pulling back along an injective restriction gives the kernel action in Step
4(ii). The tower of power-class maps is expressed by the composite `ψ ∘ res`. -/
theorem fixes_fiber_of_kernel_restriction [MulDistribMulAction G C] (g : G)
    (res : A →* C) (hinj : Function.Injective res) (hres : ∀ a, res (g • a) = g • res a)
    (ψ : C →* B) (y : C) (hy : g • y = y) (hker : ∀ w, ψ w = 1 → g • w = w)
    (a : A) (ha : ψ (res a) = ψ y) : g • a = a := by
  have he := hker (res a / y) (by rw [map_div, ha, div_self'])
  rw [smul_div', hy] at he
  exact hinj ((hres a).trans (div_left_inj.mp he))

/-- The character restriction used in Step 4(ii) is injective. The geometric
group is generated by a subgroup H and a translation T. Inner conjugation
takes T to T^(b+1), so a character trivial on H is also trivial on T. -/
theorem character_trivial_of_restriction {Q : Type*} [Group Q]
    (n b : ℕ) (cop : b.Coprime n) (H : Subgroup Q) (T t : Q)
    (hgen : Subgroup.closure (insert T (H : Set Q)) = ⊤)
    (conj : t * T * t⁻¹ = T ^ (b+1)) (χ : Q →* A)
    (torsion : ∀ q, χ q ^ n = 1) (hH : ∀ q ∈ H, χ q = 1) : χ = 1 := by
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro q hq
  rcases hq with hq | hq
  · subst q
    have h := congrArg χ conj
    simp only [map_mul, map_inv, map_pow, mul_inv_cancel_comm, pow_succ] at h
    have hb : χ T ^ b = 1 := by
      apply mul_right_cancel (b := χ T)
      simpa only [one_mul] using h.symm
    exact (pow_eq_one_iff_of_coprime cop).1 ⟨hb, torsion _⟩
  · exact hH q hq

end FixedLift

section RationalRepresentative

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- On normalized elements, powers have unique roots when the leading-coefficient
map fixes roots of unity. -/
theorem normalized_root_unique {A : Type*} [CommGroup A] (lc : A →* A) (n : ℕ)
    (hmu : ∀ ζ : A, ζ ^ n = 1 → lc ζ = ζ) {a b : A}
    (ha : lc a = 1) (hb : lc b = 1) (hp : a ^ n = b ^ n) : a = b := by
  have h := hmu (a / b) (by rw [div_pow, hp, div_self'])
  rw [map_div, ha, hb, div_self'] at h
  exact div_eq_one.mp h.symm

/-- A multiplicative lift of the ratios to a cocycle descends the power class. -/
theorem descend_of_lifted_cocycle (n : ℕ) (x : Lˣ) (r : Gal(L/K) → Lˣ)
    (coc : groupCohomology.IsMulCocycle₁ r) (hr : ∀ σ, r σ ^ n = σ • x / x) :
    ∃ a : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom a * h ^ n := by
  obtain ⟨h, hh⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units r coc
  let v := x / h ^ n
  have hv (σ : Gal(L/K)) : σ • v = v := by
    have hs := hr σ
    rw [← hh σ, div_pow] at hs
    change σ • (x / h ^ n) = _
    rw [smul_div', smul_pow']
    change _ = x / h ^ n
    exact div_eq_div_iff_div_eq_div.mp hs.symm
  obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (v : L)).mpr
    fun σ => congrArg Units.val (hv σ)
  have hw0 : w ≠ 0 := by
    intro h
    exact v.ne_zero (hw ▸ (by simp [h] : algebraMap K L w = 0))
  refine ⟨Units.mk0 w hw0, h, ?_⟩
  have hbase : Units.map (algebraMap K L).toMonoidHom (Units.mk0 w hw0) = v := Units.ext hw
  rw [hbase, div_mul_cancel]

/-- A Galois-fixed power class with fixed leading coefficient has a
representative in the base field. Here the output of `lc` is viewed as a
constant in the extension. Idempotence expresses that constants are their
own leading coefficient. The proof constructs the normalized-root cocycle
and applies Noether's multiplicative Hilbert 90. -/
theorem exists_base_representative (n : ℕ) (x : Lˣ) (lc : Lˣ →* Lˣ)
    (hid : ∀ y, lc (lc y) = lc y)
    (hequiv : ∀ (σ : Gal(L/K)) y, lc (σ • y) = σ • lc y)
    (hmu : ∀ ζ : Lˣ, ζ ^ n = 1 → lc ζ = ζ)
    (hlead : ∀ σ : Gal(L/K), σ • lc x = lc x)
    (hclass : ∀ σ : Gal(L/K), ∃ y : Lˣ, σ • x / x = y ^ n) :
    ∃ a : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom a * h ^ n := by
  have hroots (σ : Gal(L/K)) : ∃ z : Lˣ, lc z = 1 ∧ z ^ n = σ • x / x := by
    obtain ⟨y, hy⟩ := hclass σ
    have hy' := congrArg lc hy
    rw [map_div, hequiv, hlead, div_self', map_pow] at hy'
    exact ⟨y / lc y, by simp [hid], by rw [div_pow, ← hy', div_one, hy]⟩
  choose r hn hr using hroots
  have coc : groupCohomology.IsMulCocycle₁ r := by
    intro σ τ
    apply normalized_root_unique lc n hmu (hn _) (by rw [map_mul, hequiv, hn, hn, smul_one, one_mul])
    rw [hr, mul_pow, ← smul_pow', hr, hr, smul_div', mul_smul]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  exact descend_of_lifted_cocycle n x r coc hr


/-- Restriction to a geometric fixed field detects power classes whenever
restriction to its subgroup detects characters with values in roots of unity. -/
theorem fixedField_powerClass_injective_of_characters (n : ℕ) (H : Subgroup Gal(L/K))
    (detect : ∀ χ : Gal(L/K) →* Lˣ, (∀ q, χ q ^ n = 1) → (∀ q ∈ H, χ q = 1) → χ = 1)
    (hmu : ∀ (q : Gal(L/K)) (ζ : Lˣ), ζ ^ n = 1 → q • ζ = ζ) :
    Function.Injective (Units.ModPow.map (algebraMap K (IntermediateField.fixedField H)).toMonoidHom n) := by
  apply (injective_iff_map_eq_one _).2
  intro ξ hξ
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective ξ
  obtain ⟨y, hy⟩ := Units.ModPow.mk_eq_one_iff.mp hξ
  let E := IntermediateField.fixedField H
  let incl := Units.map E.val.toMonoidHom
  let u : Lˣ := incl y
  have hup : u ^ n = Units.map (algebraMap K L).toMonoidHom a := by
    change (incl y) ^ n = _
    rw [← map_pow, ← hy]
    rfl
  have hpow (σ : Gal(L/K)) : σ • u ^ n = u ^ n := by
    rw [hup]
    apply Units.ext
    exact σ.commutes _
  let χ := rootCharacter n u hpow hmu
  have hn (σ : Gal(L/K)) : χ σ ^ n = 1 := by
    change ((σ • u) / u) ^ n = 1
    rw [div_pow, ← smul_pow', hpow, div_self']
  have hH (σ : Gal(L/K)) (hσ : σ ∈ H) : χ σ = 1 := by
    apply div_eq_one.mpr
    apply Units.ext
    exact (IntermediateField.mem_fixedField_iff H _).1 y.val.property σ hσ
  have hone := detect χ hn hH
  have hu (σ : Gal(L/K)) : σ (u : L) = u := by
    have heq : σ • u / u = 1 := DFunLike.congr_fun hone σ
    exact congrArg Units.val (div_eq_one.mp heq)
  obtain ⟨k, hk⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (u : L)).mpr hu
  have hk0 : k ≠ 0 := by
    intro h
    exact u.ne_zero (hk ▸ (by simp [h] : algebraMap K L k = 0))
  apply Units.ModPow.mk_eq_one_iff.mpr
  refine ⟨Units.mk0 k hk0, Units.ext ?_⟩
  apply (algebraMap K L).injective
  change algebraMap K L (a : K) = algebraMap K L (k ^ n)
  rw [map_pow, hk]
  exact congrArg Units.val hup.symm

/-- Under the generator and conjugacy hypotheses in Step 4(ii), passage
from the base field to the fixed field of H is injective on power classes.
This supplies the kernel-detection hypothesis in `fixed_of_fixed_restriction`. -/
theorem fixedField_powerClass_injective (n b : ℕ) (cop : b.Coprime n)
    (H : Subgroup Gal(L/K)) (T t : Gal(L/K))
    (hgen : Subgroup.closure (insert T (H : Set Gal(L/K))) = ⊤)
    (conj : t * T * t⁻¹ = T ^ (b+1))
    (hmu : ∀ (q : Gal(L/K)) (ζ : Lˣ), ζ ^ n = 1 → q • ζ = ζ) :
    Function.Injective (Units.ModPow.map (algebraMap K (IntermediateField.fixedField H)).toMonoidHom n) :=
  fixedField_powerClass_injective_of_characters n H
    (character_trivial_of_restriction n b cop H T t hgen conj) hmu

/-- Galois action on units modulo powers, induced by the action on the field. -/
scoped instance powerClassAction (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    MulDistribMulAction Gal(L/K) (Units.ModPow L n) where
  smul σ := Units.ModPow.map (σ : L →* L) n
  one_smul c := QuotientGroup.induction_on c fun _ ↦ rfl
  mul_smul _ _ c := QuotientGroup.induction_on c fun _ ↦ rfl
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- Steps 4 and 5 together, on the actual power-class quotient. The
normalization hypothesis records that the leading coefficients in the fiber
have roots in the chosen coefficient extension. The abelian quotient ε is
the finite cyclotomic action in the geometric application. -/
theorem base_class_in_fiber {B U : Type*} [CommGroup B] [CommGroup U]
    (n b : ℕ) (cop : b.Coprime n) (φ : Units.ModPow L n →* B)
    (x : B) (nonempty : ∃ a, φ a = x) (σ : Gal(L/K))
    (stable : ∀ (g : Gal(L/K)) a, φ a = x → φ (g • a) = x)
    (scalar : ∀ w, φ w = 1 → σ • w = w ^ (b+1))
    (ε : Gal(L/K) →* U) (ker_trivial : ∀ k, ε k = 1 → ∀ a, φ a = x → k • a = a)
    (lc : Lˣ →* Lˣ) (hid : ∀ y, lc (lc y) = lc y)
    (hequiv : ∀ (g : Gal(L/K)) y, lc (g • y) = g • lc y)
    (hmu : ∀ ζ : Lˣ, ζ ^ n = 1 → lc ζ = ζ)
    (canNormalize : ∀ v : Lˣ, φ (v : Units.ModPow L n) = x → ∃ z : Lˣ, lc v = z ^ n) :
    ∃ a : Kˣ, φ (Units.ModPow.map (algebraMap K L).toMonoidHom n (a : Units.ModPow K n)) = x := by
  obtain ⟨ξ, ⟨hξ, hfix⟩, _⟩ := unique_galois_fixed_lift n b cop φ x nonempty σ stable
    (fun w _ ↦ Units.ModPow.pow_eq_one w) scalar ε ker_trivial
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective ξ
  have hvx : φ (v : Units.ModPow L n) = x := hv ▸ hξ
  obtain ⟨z, hz⟩ := canNormalize v hvx
  let u := v / lc v
  have hnorm : lc u = 1 := by simp [u, hid]
  have huξ : (u : Units.ModPow L n) = ξ := by
    rw [← hv]
    apply Units.ModPow.mk_eq_mk_iff.mpr
    exact ⟨z⁻¹, by simp [u, hz, div_eq_mul_inv]⟩
  have hclass (g : Gal(L/K)) : ∃ w : Lˣ, g • u / u = w ^ n := by
    have heq : (↑(g • u) : Units.ModPow L n) = (u : Units.ModPow L n) := by
      change g • (u : Units.ModPow L n) = (u : Units.ModPow L n)
      rw [huξ, hfix]
    obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff.mp heq
    exact ⟨w, by rw [hw, mul_div_cancel_left]⟩
  obtain ⟨a, h, ha⟩ := exists_base_representative n u lc hid hequiv hmu
    (fun g ↦ by rw [hnorm, smul_one]) hclass
  refine ⟨a, ?_⟩
  have hbase : (u : Units.ModPow L n) = Units.ModPow.map (algebraMap K L).toMonoidHom n
      (a : Units.ModPow K n) := Units.ModPow.mk_eq_mk_iff.mpr ⟨h, ha⟩
  rw [← hbase, huξ, hξ]

end RationalRepresentative

section LaurentLeadingCoefficient

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- Leading coefficient, embedded back into the function field. -/
noncomputable def expansionLC (q : L →ₐ[C] LaurentSeries C) : Lˣ →* Lˣ :=
  (Units.map (algebraMap C L).toMonoidHom).comp {
    toFun := fun u ↦ Units.mk0 (q (u : L)).leadingCoeff
      (HahnSeries.leadingCoeff_ne_zero.mpr ((map_ne_zero q).2 u.ne_zero))
    map_one' := Units.ext (by simp)
    map_mul' := fun a b ↦ Units.ext (by simp [HahnSeries.leadingCoeff_mul]) }

private theorem expansionLC_val (q : L →ₐ[C] LaurentSeries C) (a : Lˣ) :
    (expansionLC q a : L) = algebraMap C L (q (a : L)).leadingCoeff := rfl

theorem expansionLC_const (q : L →ₐ[C] LaurentSeries C) (c : C) {a : Lˣ}
    (ha : (a : L) = algebraMap C L c) : expansionLC q a = a := by
  apply Units.ext
  rw [expansionLC_val, ha, q.commutes]
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]

theorem expansionLC_idempotent (q : L →ₐ[C] LaurentSeries C) (a : Lˣ) :
    expansionLC q (expansionLC q a) = expansionLC q a :=
  expansionLC_const q _ rfl

/-- If the coefficients contain a primitive n-th root, all n-th roots of
unity in the function field are constants and are unchanged by normalization. -/
theorem expansionLC_fixes_roots (q : L →ₐ[C] LaurentSeries C) (n : ℕ) [NeZero n]
    {ζ : C} (hζ : IsPrimitiveRoot ζ n) (a : Lˣ) (ha : a ^ n = 1) : expansionLC q a = a := by
  have hp : IsPrimitiveRoot (algebraMap C L ζ) n :=
    hζ.map_of_injective (algebraMap C L).injective
  obtain ⟨i, _, hi⟩ := hp.eq_pow_of_pow_eq_one (show (a : L) ^ n = 1 from congrArg Units.val ha)
  exact expansionLC_const q (ζ ^ i) (by rw [map_pow, hi])

/-- A coefficientwise field action commutes with the leading coefficient.
Both series have the same least exponent with nonzero coefficient. -/
theorem expansionLC_equivariant (q : L →ₐ[C] LaurentSeries C)
    (σ : L ≃+* L) (τ : C ≃+* C) (constants : ∀ c, σ (algebraMap C L c) = algebraMap C L (τ c))
    (coeffs : ∀ f i, (q (σ f)).coeff i = τ ((q f).coeff i)) (a : Lˣ) :
    expansionLC q (Units.map (σ : L →* L) a) = Units.map (σ : L →* L) (expansionLC q a) := by
  have hne : q (a : L) ≠ 0 := (map_ne_zero q).2 a.ne_zero
  have hne' : q (σ (a : L)) ≠ 0 := (map_ne_zero q).2 ((map_ne_zero σ).2 a.ne_zero)
  have ord : (q (σ (a : L))).order = (q (a : L)).order := by
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      rw [coeffs]
      apply (map_ne_zero τ).2
      exact HahnSeries.leadingCoeff_eq (x := q (a : L)) ▸ HahnSeries.leadingCoeff_ne_zero.mpr hne
    · apply HahnSeries.order_le_of_coeff_ne_zero
      intro hzero
      have hn := HahnSeries.leadingCoeff_ne_zero.mpr hne'
      rw [HahnSeries.leadingCoeff_eq, coeffs, hzero, map_zero] at hn
      exact hn rfl
  apply Units.ext
  change algebraMap C L (q (σ (a : L))).leadingCoeff = σ (algebraMap C L (q (a : L)).leadingCoeff)
  rw [constants, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, coeffs, ord]

/-- Power-class descent with the leading-coefficient hypotheses discharged
by a Laurent expansion over a coefficient field containing μₙ. The chosen
representative has first coefficient one and a Galois-invariant class. -/
theorem exists_base_representative_of_expansion {K : Type*} [Field K] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (q : L →ₐ[C] LaurentSeries C)
    (n : ℕ) [NeZero n] {ζ : C} (hζ : IsPrimitiveRoot ζ n)
    (act : ∀ σ : Gal(L/K), ∃ τ : C ≃+* C,
      (∀ c, σ (algebraMap C L c) = algebraMap C L (τ c)) ∧
      ∀ f i, (q (σ f)).coeff i = τ ((q f).coeff i))
    (x : Lˣ) (hx : (q (x : L)).leadingCoeff = 1)
    (hclass : ∀ σ : Gal(L/K), σ • (x : Units.ModPow L n) = (x : Units.ModPow L n)) :
    ∃ a : Kˣ, ∃ h : Lˣ, x = Units.map (algebraMap K L).toMonoidHom a * h ^ n := by
  have h1 : expansionLC q x = 1 := Units.ext (by rw [expansionLC_val, hx, map_one]; rfl)
  apply exists_base_representative n x (expansionLC q) (expansionLC_idempotent q)
    _ (expansionLC_fixes_roots q n hζ) (fun _ ↦ by rw [h1, smul_one])
  · intro σ
    obtain ⟨w, hw⟩ := Units.ModPow.mk_eq_mk_iff.mp (hclass σ)
    change σ • x = x * w ^ n at hw
    exact ⟨w, by rw [hw, mul_div_cancel_left]⟩
  · intro σ u
    obtain ⟨τ, hc, hq⟩ := act σ
    exact expansionLC_equivariant q σ.toRingEquiv τ hc hq u

end LaurentLeadingCoefficient

end OggCES.KummerGalois
