module

public import OggCES.LocalRoot
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Clearing the local rational factors in a Kummer root and assembling its
coefficients in the global ring of integers. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.RootDenominators

open PowerSeries IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField

/-- A nonzero leading coefficient singles out at most one local branch of a root. -/
theorem eq_of_pow_of_constant {K : Type*} [Field K] [CharZero K] {a b : PowerSeries K}
    {n : ℕ} (hn : 0 < n) (hc : constantCoeff a = constantCoeff b) (hz : constantCoeff b ≠ 0)
    (hpow : a^n = b^n) : a = b := by
  let s := ∑ i ∈ Finset.range n, a^i * b^(n-1-i)
  have hs : constantCoeff s = (n : K) * (constantCoeff b)^(n-1) := by
    simp only [s, map_sum, map_mul, map_pow, hc, ← pow_add]
    have hi (i : ℕ) (h : i ∈ Finset.range n) : i + (n-1-i) = n-1 := by
      have := Finset.mem_range.mp h
      omega
    simp [Finset.sum_congr rfl (fun i h ↦ congrArg ((constantCoeff b)^·) (hi i h))]
  have nz : s ≠ 0 := fun h ↦ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz))
    (hs.symm.trans (h ▸ map_zero _))
  have hm : s*(a-b) = 0 := (geom_sum₂_mul a b n).trans (sub_eq_zero.mpr hpow)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left nz)

/-- Once the normalized branch of the complex root is selected, its coefficients
already lie in the coefficient field of its normalized power. -/
theorem normalized_root_descends {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (ι : K →+* L) {n : ℕ} (hn : 0 < n) (f : PowerSeries K) (g : PowerSeries L)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (power : g^n = map ι f) :
    ∃ S : PowerSeries K, constantCoeff S = 1 ∧ S^n = f ∧ map ι S = g := by
  obtain ⟨S,h₁,h₂⟩ := LocalRoot.exists_root_of_isUnit n hn (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hn.ne' : (n : K) ≠ 0)) f hf
  refine ⟨S.val, h₁, h₂, eq_of_pow_of_constant hn ?_ (hg ▸ one_ne_zero) ?_⟩
  · rw [hg, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h₁, map_one]
  · rw [← map_pow, h₂, power]

/-- Clear the denominator B of a local presentation (A/B)·H of the root.
The input is checked on nth powers, so it can be read from the radicand. -/
theorem clear_root {R K : Type*} [CommRing R] [Field K] [CharZero K] (ι : R →+* K)
    {n : ℕ} (hn : 0 < n) (S : PowerSeries K) (A B H E : PowerSeries R)
    (equal_leading : constantCoeff (S * map ι B) = constantCoeff (map ι (A*H)))
    (nonzero : constantCoeff (map ι (A*H)) ≠ 0)
    (power : S^n * (map ι B)^n = (map ι (A*H))^n) (clears : B ∣ E) :
    ∃ W : PowerSeries R, map ι W = map ι E * S := by
  have e : S * map ι B = map ι (A*H) :=
    eq_of_pow_of_constant hn equal_leading nonzero (by rwa [mul_pow])
  obtain ⟨Q,rfl⟩ := clears
  refine ⟨Q*(A*H),?_⟩
  rw [map_mul, ← e, map_mul]
  ring

/-- For a translated root the two denominators are cancelled by the same
global polynomial at q and at ζq. No integrality of their reciprocals is needed. -/
theorem clear_translated_root {R K : Type*} [CommRing R] [Field K] [CharZero K] (ι : R →+* K)
    {n : ℕ} (hn : 0 < n) (S : PowerSeries K) (P Q H F : PowerSeries R) (ζ : R)
    (hs : constantCoeff S = 1) (hh : constantCoeff H = 1)
    (hp : ι (constantCoeff P) ≠ 0) (hq : ι (constantCoeff Q) ≠ 0)
    (power : S^n * (map ι (rescale ζ Q * P))^n = (map ι ((rescale ζ P * Q)*H))^n)
    (hP : P ∣ F) (hQ : Q ∣ F) :
    ∃ W : PowerSeries R, map ι W = map ι (F * rescale ζ F) * S := by
  have ec (g : PowerSeries R) : constantCoeff (map ι g) = ι (constantCoeff g) := by
    simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]
  have er (g : PowerSeries R) : constantCoeff (rescale ζ g) = constantCoeff g := by
    simp only [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]
  apply clear_root ι hn S (rescale ζ P * Q) (rescale ζ Q * P) H _ _ _ power
  · rw [mul_comm (rescale ζ Q)]
    exact mul_dvd_mul hP (map_dvd (rescale ζ) hQ)
  · simp [ec,er,hs,hh,mul_comm]
  · simpa [ec,er,hh] using mul_ne_zero hp hq

/-- Coefficientwise integrality at every nonarchimedean completion glues to
one actual series over the ring of integers. -/
theorem integral_series_of_completions {K : Type*} [Field K] [NumberField K] (f : PowerSeries K)
    (local_data : ∀ v : HeightOneSpectrum (𝓞 K), ∃ w : PowerSeries (v.adicCompletionIntegers K),
      map (algebraMap _ (v.adicCompletion K)) w = map (algebraMap K (v.adicCompletion K)) f) :
    ∃ w : PowerSeries (𝓞 K), map (algebraMap (𝓞 K) K) w = f := by
  have integral (i : ℕ) : coeff i f ∈ (algebraMap (𝓞 K) K).range := by
    apply mem_integers_of_valuation_le_one
    intro v
    obtain ⟨w,hw⟩ := local_data v
    have hc := congrArg (coeff i) hw
    simp only [coeff_map] at hc
    have mem := (coeff i w).property
    rw [mem_adicCompletionIntegers] at mem
    rw [← valuedAdicCompletion_eq_valuation' v]
    change Valued.v (algebraMap K (v.adicCompletion K) (coeff i f)) ≤ 1
    rw [← hc]
    exact mem
  choose c hc using integral
  exact ⟨mk c, PowerSeries.ext fun i ↦ by simpa only [coeff_map,coeff_mk] using hc i⟩

/-- All coefficients have a common integral model at a finite place. -/
def IntegralAt {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (f : PowerSeries K) : Prop :=
  ∃ w : PowerSeries (v.adicCompletionIntegers K),
    map (algebraMap _ (v.adicCompletion K)) w = map (algebraMap K (v.adicCompletion K)) f

theorem IntegralAt.nsmul {K : Type*} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
    {f : PowerSeries K} (hf : IntegralAt v f) (a : ℕ) : IntegralAt v (a • f) := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨a • w, by simp only [map_nsmul, hw]⟩

/-- A scalar in a completed number field can be made integral with a
positive rational integer. The norm of a nonzero denominator ideal suffices. -/
theorem integer_clears_local_scalar {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    ∃ a : ℕ, 0 < a ∧ (a : v.adicCompletion K) * x ∈ v.adicCompletionIntegers K := by
  obtain ⟨b,hb,hx⟩ := adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v x
  let I : Ideal (𝓞 K) := Ideal.span {b}
  have nz : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp I.absNorm_mem
  refine ⟨I.absNorm, Nat.pos_of_ne_zero (fun h ↦ nz (Ideal.absNorm_eq_zero_iff.mp h)), ?_⟩
  let j := algebraMap (𝓞 K) (v.adicCompletion K)
  have eqn : (I.absNorm : v.adicCompletion K) = j b * j c := by
    simpa only [map_natCast, map_mul] using congrArg j hc
  have cmem : j c ∈ v.adicCompletionIntegers K :=
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K) c).property
  rw [eqn, mul_comm _ x, ← mul_assoc]
  exact (v.adicCompletionIntegers K).mul_mem _ _ hx cmem

/-- A local presentation as a scalar times an integral series yields one
denominator for the full series, independently of the coefficient index. -/
theorem bounded_of_scalar_times_integral {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (f : PowerSeries K) (x : v.adicCompletion K)
    (u : PowerSeries (v.adicCompletionIntegers K))
    (eqn : map (algebraMap K (v.adicCompletion K)) f =
      C x * map (algebraMap _ (v.adicCompletion K)) u) :
    ∃ a : ℕ, 0 < a ∧ IntegralAt v (a • f) := by
  obtain ⟨a,ha,hx⟩ := integer_clears_local_scalar v x
  refine ⟨a,ha, C ⟨(a : v.adicCompletion K) * x, hx⟩ * u, ?_⟩
  rw [map_mul, map_C, map_nsmul, eqn, nsmul_eq_mul, ← mul_assoc]
  congr 1
  change C ((a : v.adicCompletion K) * x) = _
  rw [map_mul, map_natCast]

/-- One positive rational integer clears all coefficients simultaneously if local
denominators occur at finitely many places and are bounded at each such place. -/
theorem bounded_series_of_finite_bad {K : Type*} [Field K] [NumberField K] (f : PowerSeries K)
    (bad : Finset (HeightOneSpectrum (𝓞 K))) (good : ∀ v ∉ bad, IntegralAt v f)
    (bounded : ∀ v ∈ bad, ∃ a : ℕ, 0 < a ∧ IntegralAt v (a • f)) :
    ∃ a : ℕ, 0 < a ∧ ∃ w : PowerSeries (𝓞 K), map (algebraMap (𝓞 K) K) w = a • f := by
  classical
  choose a pos ha using fun v : bad ↦ bounded v v.property
  let M := ∏ v : bad, a v
  refine ⟨M, Finset.prod_pos (fun v _ ↦ pos v), integral_series_of_completions _ (fun v ↦ ?_)⟩
  by_cases hv : v ∈ bad
  · let t : bad := ⟨v,hv⟩
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ t)
    have h := (ha t).nsmul b
    change IntegralAt (t : HeightOneSpectrum (𝓞 K)) (M • f)
    rw [show M = b * a t from hb.trans (Nat.mul_comm ..), mul_smul]
    exact h
  · exact (good v hv).nsmul M

/-- A normalized branch of a root of A/B is integral wherever B(0) and
the exponent are units. -/
theorem integral_root_of_unit_denominator {O L : Type*} [CommRing O] [Nontrivial O]
    [Field L] [CharZero L] (ι : O →+* L) (n : ℕ) (hn : 0 < n) (nu : IsUnit (n : O))
    (A B : PowerSeries O) (bu : IsUnit (constantCoeff B)) (ab : constantCoeff A = constantCoeff B)
    (S : PowerSeries L) (s₁ : constantCoeff S = 1) (sp : S^n * map ι B = map ι A) :
    ∃ H : PowerSeries O, map ι H = S := by
  let b := (PowerSeries.isUnit_iff_constantCoeff.mpr bu).unit
  have be : b.val = B := IsUnit.unit_spec _
  let V := A * (↑b⁻¹ : PowerSeries O)
  have vb : V * B = A := by rw [← be]; simp [V,mul_assoc]
  have v₁ : constantCoeff V = 1 := by
    apply bu.mul_right_cancel
    simpa only [map_mul, ab, one_mul] using congrArg constantCoeff vb
  obtain ⟨H,h₁,hp⟩ := LocalRoot.exists_root_of_isUnit n hn nu V v₁
  refine ⟨H, eq_of_pow_of_constant hn ?_ (s₁ ▸ one_ne_zero) ?_⟩
  · rw [s₁, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h₁, map_one]
  · rw [← map_pow, hp]
    apply ((PowerSeries.isUnit_iff_constantCoeff.mpr bu).map (map ι)).mul_right_cancel
    rw [← map_mul,vb,sp]

/-- The finite places where a nonzero global integer ceases to be a unit
are exactly among the prime ideal factors of its principal ideal. -/
theorem finite_nonunit_places {K : Type*} [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | ¬ IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) x)}.Finite := by
  apply (Ideal.finite_factors (I := Ideal.span {x}) (by simpa [Ideal.span_singleton_eq_bot] using hx)).subset
  intro v hv
  apply (v.valuation_lt_one_iff_dvd (K := K) x).mp
  have le : v.valuation K (algebraMap (𝓞 K) K x) ≤ 1 := by
    rw [valuation_of_algebraMap]
    exact intValuation_le_one _ _
  apply lt_of_le_of_ne le
  intro eqn
  apply hv
  apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
  exact (valuedAdicCompletion_eq_valuation v x).trans eqn

private theorem map_constant {R L : Type*} [CommRing R] [CommRing L] (u : R →+* L) (X : PowerSeries R) :
    constantCoeff (map u X) = u (constantCoeff X) := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]

/-- For a normalized root of an integral Fourier fraction A/B the set of
possible local denominators is finite. One needs to analyze only places
over the exponent or dividing the nonzero constant term of B. -/
theorem almost_everywhere_integral_root {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 0 < n)
    (A B : PowerSeries (𝓞 K)) (b₀ : constantCoeff B ≠ 0) (ab : constantCoeff A = constantCoeff B)
    (S : PowerSeries K) (s₁ : constantCoeff S = 1)
    (sp : S^n * map (algebraMap (𝓞 K) K) B = map (algebraMap (𝓞 K) K) A) :
    ∃ bad : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ bad, IntegralAt v S := by
  classical
  let E := finite_nonunit_places (K := K) (n : 𝓞 K) (Nat.cast_ne_zero.mpr hn.ne')
  let T := finite_nonunit_places (constantCoeff B) b₀
  refine ⟨E.toFinset ∪ T.toFinset,fun v hv ↦ ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hv
  let j := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  let ν := algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
  let τ := algebraMap K (v.adicCompletion K)
  let _ : CharZero (v.adicCompletion K) := charZero_of_injective_ringHom (f := τ) τ.injective
  apply integral_root_of_unit_denominator ν n hn (by simpa using hv.1) (map j A) (map j B)
    (by rw [map_constant]; exact hv.2) (by rw [map_constant,map_constant,ab]) (map τ S) (by rw [map_constant,s₁,map_one])
  have tower (P : PowerSeries (𝓞 K)) :
      map ν (map j P) = map τ (map (algebraMap (𝓞 K) K) P) := by
    apply PowerSeries.ext
    intro i
    simp only [coeff_map]
    rfl
  rw [tower,tower,← map_pow,← map_mul,sp]

end OggCES.J0.RootDenominators
