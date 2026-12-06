import OggCES.OrdinaryAnalyticBranches

/-! Conjugation and analytic realization of whole factorisations after polynomial
changes of local parameter, including where the values of branches coincide. -/

section
noncomputable section
namespace OggCES.J0.ArchConvergence
open Polynomial Filter
open scoped Topology

/-- Power series absolutely summable at the indicated parameter. -/
def summableRing (q : ℂ) : Subring Series where
  carrier := {u | Summable (weight u ‖q‖)}
  zero_mem' := by
    change Summable (fun i : ℕ ↦ ‖(0:Series).coeff i‖ * ‖q‖^i)
    simp
  one_mem' := by
    exact summable_of_sum_range_le (weight_nonneg _ (norm_nonneg q)) (c := 1) fun n ↦ by
      simpa [partialNorm] using partial_C 1 (norm_nonneg q) n
  add_mem' {u v} hu hv := by
    apply summable_of_sum_range_le (weight_nonneg _ (norm_nonneg q))
    intro n
    exact (partial_add _ _ (norm_nonneg q) n).trans (add_le_add
      (hu.sum_le_tsum _ (fun i _ ↦ weight_nonneg _ (norm_nonneg q) i))
      (hv.sum_le_tsum _ (fun i _ ↦ weight_nonneg _ (norm_nonneg q) i)))
  mul_mem' {u v} hu hv := by
    apply summable_of_sum_range_le (weight_nonneg _ (norm_nonneg q))
    intro n
    exact (partial_mul _ _ (norm_nonneg q) n).trans (mul_le_mul
      (hu.sum_le_tsum _ (fun i _ ↦ weight_nonneg _ (norm_nonneg q) i))
      (hv.sum_le_tsum _ (fun i _ ↦ weight_nonneg _ (norm_nonneg q) i))
      (partial_nonneg v (norm_nonneg q) n) (tsum_nonneg (weight_nonneg _ (norm_nonneg q))))
  neg_mem' {u} hu := hu.congr fun n ↦ by simp [weight]

private theorem terms_summable (q : ℂ) (u : summableRing q) :
    Summable (fun n : ℕ ↦ ‖u.val.coeff n * q^n‖) :=
  u.property.congr fun n ↦ by simp [weight]

/-- On absolutely summable power series, the sum at a point is a ring map. -/
def sumAt (q : ℂ) : summableRing q →+* ℂ where
  toFun u := diskSum u.val q
  map_zero' := by simp [diskSum]
  map_one' := by simp [diskSum,PowerSeries.coeff_one]
  map_add' u v := by
    simpa only [diskSum,Subring.coe_add,map_add,add_mul] using
      (Summable.tsum_add (terms_summable q u).of_norm (terms_summable q v).of_norm)
  map_mul' u v := by
    rw [show (u*v).val = u.val*v.val from rfl]
    unfold diskSum
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (terms_summable q u) (terms_summable q v)]
    apply tsum_congr
    intro n
    rw [PowerSeries.coeff_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp ha, pow_add]
    ring

private def constAt (q : ℂ) : ℂ →+* summableRing q :=
  PowerSeries.C.codRestrict _ fun a ↦ summable_of_sum_range_le
    (weight_nonneg _ (norm_nonneg q)) (partial_C a (norm_nonneg q))

private def varAt (q : ℂ) : summableRing q := ⟨PowerSeries.X, by
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  have e : 1 ≠ n := by simpa [eq_comm] using hn
  simp [weight,PowerSeries.coeff_X,e.symm]⟩

private def polyAt (q : ℂ) : ℂ[X] →+* summableRing q := eval₂RingHom (constAt q) (varAt q)

private theorem sum_poly (q : ℂ) : (sumAt q).comp (polyAt q) = evalRingHom q := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [polyAt]
    change (∑' n : ℕ, (PowerSeries.C a).coeff n*q^n) = a
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [PowerSeries.coeff_C,hn]
  · simp [polyAt]
    change (∑' n : ℕ, (PowerSeries.X : Series).coeff n*q^n) = q
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X,hn]

private theorem value_poly (q : ℂ) : (summableRing q).subtype.comp (polyAt q) = Polynomial.coeToPowerSeries.ringHom := by
  apply Polynomial.ringHom_ext <;> simp [polyAt,constAt,varAt]
  intro a
  rfl

/-- Formal substitution of an arbitrary polynomial local parameter. -/
def polynomialParameter (A : ℂ[X]) : ℂ[X] →+* Series := eval₂RingHom PowerSeries.C (A : Series)

private theorem parameter_natural (σ : ℂ →+* ℂ) (A : ℂ[X]) :
    (PowerSeries.map σ).comp (polynomialParameter A) = (polynomialParameter (A.map σ)).comp (mapRingHom σ) := by
  apply Polynomial.ringHom_ext <;> simp [polynomialParameter]

private def convPoly : ℂ[X] →+* convergentRing :=
  Polynomial.coeToPowerSeries.ringHom.codRestrict _ converges_polynomial

private def parameterConv (A : ℂ[X]) : ℂ[X] →+* convergentRing :=
  eval₂RingHom (PowerSeries.C.codRestrict _ converges_C) (convPoly A)

private theorem value_conv (A : ℂ[X]) : convergentRing.subtype.comp (parameterConv A) = polynomialParameter A := by
  apply Polynomial.ringHom_ext <;> simp [parameterConv,polynomialParameter,convPoly] <;> intros <;> rfl

private def paramAt (q : ℂ) (A : ℂ[X]) : ℂ[X] →+* summableRing q :=
  eval₂RingHom (constAt q) (polyAt q A)

private theorem value_param (q : ℂ) (A : ℂ[X]) : (summableRing q).subtype.comp (paramAt q A) = polynomialParameter A := by
  apply Polynomial.ringHom_ext
  · intro a; simp [paramAt,polynomialParameter,constAt]; rfl
  · simpa [paramAt,polynomialParameter] using DFunLike.congr_fun (value_poly q) A

private theorem sum_param (q : ℂ) (A : ℂ[X]) : (sumAt q).comp (paramAt q A) = evalRingHom (A.eval q) := by
  apply Polynomial.ringHom_ext
  · intro a
    simpa [paramAt,polyAt] using DFunLike.congr_fun (sum_poly q) (C a)
  · simpa [paramAt] using DFunLike.congr_fun (sum_poly q) A

/-- Simultaneous analytic realization of every factor of a formally split
monic polynomial after conjugating its coefficients. The ramified polynomialParameter
may be any polynomial, for example β+t^e. Special fibre roots may coincide.
The equality of polynomials on the entire disc retains all multiplicities. -/
theorem conjugate_local_splitting {I : Type*} [Fintype I] (σ : ℂ →+* ℂ)
    (P : ℂ[X][X]) (A : ℂ[X]) (u : I → Series)
    (splits : P.map (polynomialParameter A) = ∏ i, (X-C (u i))) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, AnalyticOnNhd ℂ (diskSum (PowerSeries.map σ (u i))) (Metric.ball 0 r)) ∧
      ∀ t ∈ Metric.ball (0:ℂ) r,
        (P.map (mapRingHom σ)).map (evalRingHom ((A.map σ).eval t)) =
          ∏ i, (X-C (diskSum (PowerSeries.map σ (u i)) t)) := by
  classical
  let Q := P.map (mapRingHom σ)
  let B := A.map σ
  let v (i : I) := PowerSeries.map σ (u i)
  have fac : Q.map (polynomialParameter B) = ∏ i, (X-C (v i)) := by
    have mapped := congrArg (Polynomial.map (PowerSeries.map σ)) splits
    simpa only [Q,B,v,Polynomial.map_map,parameter_natural,Polynomial.map_prod,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C] using mapped
  let R := Q.map (parameterConv B)
  have val : R.map convergentRing.subtype = Q.map (polynomialParameter B) := by rw [Polynomial.map_map,value_conv]
  have nR : R ≠ 0 := by
    intro z
    have e := val.symm.trans (congrArg (Polynomial.map convergentRing.subtype) z)
    rw [fac,Polynomial.map_zero] at e
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (monic_X_sub_C (v i)).ne_zero) e
  have conv (i : I) : Converges (v i) := by
    apply algebraic_converges R nR
    rw [← Polynomial.eval_map,val,fac,Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  choose radii pos sums using fun i ↦ conv i
  have near : ∀ᶠ t : ℂ in 𝓝 0, ∀ i : I, t ∈ Metric.ball (0:ℂ) (radii i) :=
    (Filter.eventually_all).mpr fun i ↦ Metric.ball_mem_nhds _ (pos i)
  choose ρ hp an sm using fun i ↦ analytic_sum (conv i)
  have na : ∀ᶠ t : ℂ in 𝓝 0, ∀ i : I, t ∈ Metric.ball (0:ℂ) (ρ i) :=
    (Filter.eventually_all).mpr fun i ↦ Metric.ball_mem_nhds _ (hp i)
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp (near.and na)
  refine ⟨r,hr,fun i t ht ↦ an i t ((small ht).2 i),fun t ht ↦ ?_⟩
  let V (i : I) : summableRing t := ⟨v i,summable_smaller (norm_nonneg _) (mem_ball_zero_iff.mp ((small ht).1 i)).le (sums i)⟩
  have eq : Q.map (paramAt t B) = ∏ i, (X-C (V i)) := by
    apply Polynomial.map_injective (summableRing t).subtype Subtype.val_injective
    simp only [Polynomial.map_map,value_param,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact fac
  have mapped := congrArg (Polynomial.map (sumAt t)) eq
  change Q.map (evalRingHom (B.eval t)) = ∏ i, (X-C (diskSum (v i) t))
  simp only [Polynomial.map_map,sum_param,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at mapped
  exact mapped

end OggCES.J0.ArchConvergence
