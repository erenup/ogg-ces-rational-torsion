module

public import OggCES.PadicDiscEmbedding
public import OggCES.DistinguishedPowers
public import OggCES.PoleClearing
public import OggCES.RootDenominators

/-! Divisors of a clearing function on the p-adic disc yield actual
divisibility in ℤ_p[[q]], including multiplicities. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.PadicDisc

open Polynomial
open scoped Polynomial Topology

variable (p : ℕ) [Fact p.Prime]

private theorem discPolynomial_complex (P : ℤ_[p][X]) :
    P.map (coeffMap p ℂ_[p]) =
      (Weierstrass.discPolynomial P).map (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  rw [Weierstrass.discPolynomial,Polynomial.map_map,Polynomial.map_map]
  congr 1

/-- All roots of a distinguished polynomial over the completed algebraic
closure come from roots over the algebraic closure and lie in the open disk. -/
theorem root_norm_lt_one {P : ℤ_[p][X]} (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {β : ℂ_[p]} (hβ : (P.map (coeffMap p ℂ_[p])).IsRoot β) : ‖β‖ < 1 := by
  classical
  let Q := Weierstrass.discPolynomial P
  let e := algebraMap (PadicAlgCl p) ℂ_[p]
  have hm : (P.map (coeffMap p ℂ_[p])).Monic := hP.monic.map _
  have mem := (Polynomial.mem_roots hm.ne_zero).mpr hβ
  rw [discPolynomial_complex, (IsAlgClosed.splits Q).roots_map] at mem
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp mem
  have nz : Q ≠ 0 := ((hP.monic.map _).map _).ne_zero
  have h := Weierstrass.norm_lt_one_of_distinguished_root hP ((Polynomial.mem_roots nz).mp ha)
  simpa only [norm_algebraMap'] using h

/-- A distinguished denominator not vanishing at zero divides the actual
integral clearing series if that series vanishes to sufficient order on
the punctured disk at each root of the denominator. -/
theorem distinguished_dvd_clearing_series (D : ℤ_[p][X])
    (hD : D.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (d₀ : D.coeff 0 ≠ 0)
    (F : Weierstrass.Series p)
    (orders : ∀ β : ℂ_[p], β ≠ 0 → ‖β‖ < 1 → (D.map (coeffMap p ℂ_[p])).IsRoot β →
      (((D.map (coeffMap p ℂ_[p])).rootMultiplicity β : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (value p ℂ_[p] F) β) :
    (D : Weierstrass.Series p) ∣ F := by
  classical
  by_cases hf : F = 0
  · simp [hf]
  let W := Weierstrass.prepare F hf
  let e := coeffMap p ℂ_[p]
  have inj : Function.Injective e := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  have Dm := hD.monic.map e
  have Wm := W.distinguished.monic.map e
  have le : (D.map e).roots ≤ (W.poly.map e).roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    simp only [Polynomial.count_roots]
    by_cases ha : (D.map e).IsRoot a
    · have nonzero : a ≠ 0 := by
        rintro rfl
        apply d₀
        apply inj
        simpa [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] using ha
      have inside := root_norm_lt_one p hD ha
      have h := orders a nonzero inside ha
      rw [order_eq_rootMultiplicity p ℂ_[p] hf inside] at h
      exact_mod_cast h
    · simp [Polynomial.rootMultiplicity_eq_zero ha]
  have div : D.map e ∣ W.poly.map e := by
    rw [(IsAlgClosed.splits (D.map e)).eq_prod_roots_of_monic Dm]
    exact ((D.map e).roots.prod_X_sub_C_dvd_iff_le_roots Wm.ne_zero).mpr le
  have divP := (Polynomial.map_dvd_map e inj hD.monic).mp div
  have divS := map_dvd Polynomial.coeToPowerSeries.ringHom divP
  rw [W.equation]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left divS _) _

/-- The integral series q^d P(j(q)) used simultaneously at all finite places. -/
def clearedJSeries (P : ℤ[X]) : PowerSeries ℤ :=
  ∑ i : Fin (P.natDegree+1), PowerSeries.C (P.coeff i) *
    JFourier.unitSeries^i.val * PowerSeries.X^(P.natDegree-i.val)

theorem clearedJSeries_value (P : ℤ[X]) {q : ℂ_[p]} (nq : q ≠ 0) (hq : ‖q‖ < 1) :
    value p ℂ_[p] (PowerSeries.map (Int.castRingHom ℤ_[p]) (clearedJSeries P)) q =
      q^P.natDegree * P.eval₂ (Int.castRingHom ℂ_[p]) (TateJ.j q) := by
  let ev := (evalAt p ℂ_[p] q hq).comp (PowerSeries.map (Int.castRingHom ℤ_[p]))
  have c (a : ℤ) : ev (PowerSeries.C a) = a := by
    simp only [ev,RingHom.comp_apply,PowerSeries.map_C]
    change value p ℂ_[p] _ q = _
    rw [value_C]
    simp
  have x : ev PowerSeries.X = q := by
    simp only [ev, RingHom.comp_apply,PowerSeries.map_X]
    exact value_X p ℂ_[p] q
  have u : ev JFourier.unitSeries = TateJ.j q * q := by
    rw [TateJ.j, div_mul_cancel₀ _ nq]
    unfold ev
    change value p ℂ_[p] _ q = TateJ.value JFourier.unitSeries q
    simp only [value,TateJ.value,PowerSeries.coeff_map,map_intCast,Int.coe_castRingHom]
  change ev (clearedJSeries P) = _
  rw [clearedJSeries, map_sum, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : i.val+(P.natDegree-i.val)=P.natDegree := by omega
  simp only [map_mul,map_pow,c,x,u,mul_pow,Int.coe_castRingHom]
  have he := pow_add q i.val (P.natDegree-i.val)
  rw [e] at he
  rw [he]
  ring

/-- The same global integral Fourier series clears a distinguished local
denominator whenever P vanishes with sufficient multiplicity at the j-values
of that denominator's roots. The comparison includes ramification in q. -/
theorem distinguished_dvd_clearedJ (D : ℤ_[p][X])
    (hD : D.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) (d₀ : D.coeff 0 ≠ 0)
    (P : ℤ[X]) (nz : P ≠ 0)
    (zeros : ∀ β : ℂ_[p], β ≠ 0 → ‖β‖ < 1 → (D.map (coeffMap p ℂ_[p])).IsRoot β →
      (D.map (coeffMap p ℂ_[p])).rootMultiplicity β ≤ (P.map (Int.castRingHom ℂ_[p])).rootMultiplicity (TateJ.j β)) :
    (D : Weierstrass.Series p) ∣ PowerSeries.map (Int.castRingHom ℤ_[p]) (clearedJSeries P) := by
  apply distinguished_dvd_clearing_series p D hD d₀
  intro β nβ hβ root
  let Q := P.map (Int.castRingHom ℂ_[p])
  have qnz : Q ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ_[p]))).mpr nz
  have eqn : value p ℂ_[p] (PowerSeries.map (Int.castRingHom ℤ_[p]) (clearedJSeries P)) =ᶠ[𝓝[≠] β]
      ((id : ℂ_[p] → ℂ_[p])^P.natDegree * ((fun z ↦ Q.eval z) ∘ TateJ.j)) := by
    have small : ∀ᶠ q in 𝓝 β, ‖q‖ < 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const hβ
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,
      ((continuousAt_id (x := β)).eventually_ne nβ).filter_mono nhdsWithin_le_nhds] with q hq nq
    simpa [Q,Polynomial.eval_map] using clearedJSeries_value p P nq hq
  have hol : AnalyticAt ℂ_[p] ((fun z ↦ Q.eval z) ∘ TateJ.j) β :=
    ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ_[p]) Q) _ (Set.mem_univ _)).comp
      ((TateJ.analyticAt_value JFourier.unitSeries hβ).div analyticAt_id nβ)
  have hi : meromorphicOrderAt ((id : ℂ_[p] → ℂ_[p])^P.natDegree) β = 0 :=
    ((analyticAt_id.pow P.natDegree).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr (pow_ne_zero _ nβ)
  rw [meromorphicOrderAt_congr eqn, meromorphicOrderAt_mul (analyticAt_id.pow _).meromorphicAt hol.meromorphicAt,
    hi, zero_add,TateJ.order_comp_j _ nβ hβ,polynomial_order ℂ_[p] Q qnz]
  exact_mod_cast zeros β nβ hβ root

set_option maxHeartbeats 1200000 in
/-- The algebraicity of the finitely many Tate j-values is enough to choose
an integral polynomial with all the required local multiplicities. -/
theorem local_clearing_polynomial (D : ℤ_[p][X])
    (hD : D.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (alg : ∀ β : ℂ_[p], (D.map (coeffMap p ℂ_[p])).IsRoot β → IsAlgebraic ℤ (TateJ.j β)) :
    ∃ P : ℤ[X], P ≠ 0 ∧ ∀ β : ℂ_[p], (D.map (coeffMap p ℂ_[p])).IsRoot β →
      (D.map (coeffMap p ℂ_[p])).rootMultiplicity β ≤
        (P.map (Int.castRingHom ℂ_[p])).rootMultiplicity (TateJ.j β) := by
  classical
  let Q := D.map (coeffMap p ℂ_[p])
  have qnz : Q ≠ 0 := (hD.monic.map _).ne_zero
  let s := Q.roots.toFinset.image TateJ.j
  have algebraic (x : ℂ_[p]) (hx : x ∈ s) : IsAlgebraic ℤ x := by
    obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hx
    exact alg β ((Polynomial.mem_roots qnz).mp (Multiset.mem_toFinset.mp hβ))
  obtain ⟨P,pnz,hP⟩ := PoleClearing.polynomial_for_poles s (fun _ ↦ Q.natDegree) algebraic
  refine ⟨P,pnz,fun β root ↦ ?_⟩
  have mem : TateJ.j β ∈ s := Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots qnz).mpr root))
  have nz : P.map (Int.castRingHom ℂ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ_[p]))).mpr pnz
  have degree_bound : Q.rootMultiplicity β ≤ Q.natDegree := by
    rw [← Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans Q.card_roots'
  exact degree_bound.trans ((Polynomial.le_rootMultiplicity_iff nz).mpr (hP _ mem))

/-- One polynomial clears all denominators in a finite family of bad places,
and is a multiple of the factor already chosen to clear the complex poles.
The local input is algebraicity of j at the denominator roots. -/
theorem common_clearing_polynomial {ι : Type*} [Fintype ι] (prime : ι → ℕ)
    [∀ i, Fact (prime i).Prime] (D : (i : ι) → ℤ_[prime i][X])
    (dist : ∀ i, (D i).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[prime i]))
    (d₀ : ∀ i, (D i).coeff 0 ≠ 0)
    (alg : ∀ i (β : ℂ_[prime i]), ((D i).map (coeffMap (prime i) ℂ_[prime i])).IsRoot β →
      IsAlgebraic ℤ (TateJ.j β)) (A : ℤ[X]) (an : A ≠ 0) :
    ∃ P : ℤ[X], P ≠ 0 ∧ A ∣ P ∧ ∀ i, (D i : Weierstrass.Series (prime i)) ∣
      PowerSeries.map (Int.castRingHom ℤ_[prime i]) (clearedJSeries P) := by
  classical
  choose B bn bounds using fun i ↦ local_clearing_polynomial (prime i) (D i) (dist i) (alg i)
  let P := A * ∏ i, B i
  have nz : P ≠ 0 := mul_ne_zero an (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ bn i))
  refine ⟨P,nz,dvd_mul_right _ _,fun i ↦ ?_⟩
  apply distinguished_dvd_clearedJ (prime i) (D i) (dist i) (d₀ i) P nz
  intro β _ _ root
  have divides : B i ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem B (Finset.mem_univ i)) _
  let f := Int.castRingHom ℂ_[prime i]
  have ned : P.map f ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ_[prime i]))).mpr nz
  exact (bounds i β root).trans (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd ned
    (Polynomial.map_dvd f divides) _)

end OggCES.J0.PadicDisc
