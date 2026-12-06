import OggCES.ComplexFourierRoots
import OggCES.AnalyticBranchBounds

/-! The Laurent germ of an actual plane quotient at the distinguished cusp
agrees with its normalized rational Fourier expansion. -/

section
noncomputable section

namespace OggCES.J0.PadicDisc

open PowerSeries Filter Function UpperHalfPlane LaurentEvaluation
open scoped Topology NumberField Polynomial

def pack (t : ℤ) (V : PowerSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.single t 1 * (HahnSeries.ofPowerSeries ℤ ℂ V)

private theorem pack_unique {a b : ℤ} {A B : PowerSeries ℂ} (ha : constantCoeff A ≠ 0)
    (hb : constantCoeff B ≠ 0) (eqn : pack a A = pack b B) : a = b ∧ A = B := by
  have min {s t : ℤ} {S T : PowerSeries ℂ} (hh : pack s S = pack t T)
      (s₀ : constantCoeff S ≠ 0) : t ≤ s := by
    by_contra! less
    have e := congrArg (fun v : LaurentSeries ℂ ↦ v.coeff s) hh
    change (HahnSeries.single s 1 * (S : LaurentSeries ℂ)).coeff s =
      (HahnSeries.single t 1 * (T : LaurentSeries ℂ)).coeff s at e
    simp only [HahnSeries.coeff_single_mul,one_mul,sub_self,PowerSeries.coeff_coe] at e
    simp [show s-t < 0 by omega,s₀] at e
  obtain rfl := le_antisymm (min eqn.symm hb) (min eqn ha)
  refine ⟨rfl,HahnSeries.ofPowerSeries_injective (mul_left_cancel₀ ?_ eqn)⟩
  simpa only [ne_eq,HahnSeries.single_eq_zero_iff] using (one_ne_zero : (1:ℂ) ≠ 0)

theorem pack_eval {b : ℤ} {V : PowerSeries ℂ} {q v : ℂ} (hq : q ≠ 0)
    (h : HasSum (fun n : ℕ ↦ V.coeff n * q^n) v) : Evaluates (pack b V) q (q^b * v) := by
  let j (n : ℕ) := b + (n:ℤ)
  have inj : Injective j := by intro a c hh; dsimp [j] at hh; omega
  apply (inj.hasSum_iff (fun i hi ↦ ?_)).mp
  · change HasSum (fun n : ℕ ↦ (pack b V).coeff (b+n) * q^(b+n:ℤ)) _
    simpa only [pack,HahnSeries.coeff_single_mul,add_sub_cancel_left,HahnSeries.ofPowerSeries_apply_coeff,
      one_mul,zpow_add₀ hq,zpow_natCast,mul_left_comm] using h.mul_left (q^b)
  · have lt : i < b := by
      by_contra! le
      exact hi ⟨(i-b).toNat,by dsimp only [j]; omega⟩
    change (HahnSeries.single b 1 * (V : LaurentSeries ℂ)).coeff i * q^i = 0
    simp [HahnSeries.coeff_single_mul,coeff_coe,show i-b < 0 by omega]

theorem taylor_eval {U : ℂ → ℂ} (hU : AnalyticAt ℂ U 0) :
    ∀ᶠ q in 𝓝[≠] (0:ℂ), HasSum (fun n : ℕ ↦ (taylorAtZero U).coeff n * q^n) (U q) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU.eventually_analyticAt
  have diff : DifferentiableOn ℂ U (Metric.ball 0 r) := fun q hq ↦ (hball hq).differentiableAt.differentiableWithinAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hr)] with q hq
  apply (Complex.hasSum_taylorSeries_on_ball diff hq).congr_fun
  intro n
  simp only [sub_zero,smul_eq_mul,taylorAtZero,coeff_mk,one_div]
  ring

/-- The Taylor series of an analytic germ is determined by any local convergent
power series, with convergence required only on a punctured neighbourhood. -/
theorem taylor_of_eventual_sum {F : ℂ → ℂ} (hf : AnalyticAt ℂ F 0) (S : PowerSeries ℂ)
    (he : ∀ᶠ q in 𝓝[≠] (0:ℂ), HasSum (fun n : ℕ ↦ S.coeff n * q^n) (F q)) :
    taylorAtZero F = S := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  apply sub_eq_zero.mp
  apply eq_zero_of_zero_germ
  filter_upwards [he,taylor_eval hf,self_mem_nhdsWithin] with q a b nq
  have eval := (pack_eval (b := 0) nq b).sub (pack_eval (b := 0) nq a)
  simpa only [pack,show HahnSeries.single (0:ℤ) (1:ℂ) = (1 : LaurentSeries ℂ) from rfl,one_mul,sub_self] using eval

private theorem rational_cross {x : IntegralFourier.K} {G : PowerSeries ℚ} (hG : RationalExpansion x G) :
    ∃ (u v : ℕ) (c : ℚ), c ≠ 0 ∧ JFourier.asLaurent ℂ x * HahnSeries.single (u:ℤ) 1 =
      pack v (C (c:ℂ) * map (Rat.castHom ℂ) G) := by
  obtain ⟨_,A,B,bn,ab,u,v,c,cn,h⟩ := hG
  refine ⟨u,v,c,cn,?_⟩
  let m := HahnSeries.ofPowerSeries ℤ ℂ
  let i := Int.castRingHom ℂ
  have compat (U : PowerSeries ℤ) :
      map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) U) = map i U := by ext; simp [i]
  have eqn := congrArg (m.comp (PowerSeries.map (Rat.castHom ℂ))) h
  simp only [RingHom.comp_apply,map_mul,map_pow,map_X,map_C,compat,Rat.coe_castHom] at eqn
  have val := congrArg (JFourier.asLaurent ℂ) ab
  simp only [JFourier.asLaurent,RingHom.comp_apply,map_div₀,IntegralFourier.specialize_series,
    IsFractionRing.lift_algebraMap] at val
  have nb : m (map i B) ≠ 0 := (map_ne_zero_iff m HahnSeries.ofPowerSeries_injective).mpr
    ((map_ne_zero_iff _ (PowerSeries.map_injective i Int.cast_injective)).mpr bn)
  have pow (n : ℕ) : m X ^ n = HahnSeries.single (n:ℤ) 1 := by rw [← map_pow]; exact HahnSeries.ofPowerSeries_X_pow n
  change m (map i A) / m (map i B) = JFourier.asLaurent ℂ x at val
  rw [← val,← pow,pack,← pow]
  change m (map i A) / m (map i B) * m X^u = m X^v * m (C (c:ℂ) * map (Rat.castHom ℂ) G)
  rw [map_mul,div_mul_eq_mul_div,(div_eq_iff nb)]
  exact eqn.trans (by ring)

private theorem near_poly {N : ℕ} (hn : 0 < N) (A : ℂ[X][X]) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), Evaluates (polySeries hn A) q (evaluateOnGammaZero hn A (invPoint q)) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q hq hq'
  simpa only [param_invPoint hq (mem_ball_zero_iff.mp hq')] using eval_poly hn A (invPoint q)

theorem near_poly_ne {N : ℕ} (hn : 0 < N) (A : ℂ[X][X]) (nz : polySeries hn A ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), evaluateOnGammaZero hn A (invPoint q) ≠ 0 := by
  apply (polynomial_cusp_meromorphic hn A).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro eqn
  apply nz
  apply eq_zero_of_zero_germ
  filter_upwards [eqn,near_poly hn A] with q eqn eval
  exact (show evaluateOnGammaZero hn A (invPoint q) = 0 from eqn) ▸ eval

/-- A meromorphic cusp germ evaluating a nonzero integral Fourier fraction has the
same normalized rational unit expansion as that fraction in every finite completion. -/
theorem RationalExpansion.of_cusp_evaluation {x : IntegralFourier.K} (nx : x ≠ 0)
    {G : PowerSeries ℚ} (hG : RationalExpansion x G) {Q : ℂ → ℂ} (mer : MeromorphicAt Q 0)
    (eval : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Evaluates (JFourier.asLaurent ℂ x) q (Q q)) :
    ∃ (b : ℤ) (c : ℚ) (U : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      taylorAtZero U = map (Rat.castHom ℂ) G ∧ Q =ᶠ[𝓝[≠] (0 : ℂ)] fun q ↦ q^b * (c:ℂ) * U q := by
  have nz : meromorphicOrderAt Q 0 ≠ ⊤ := by
    intro h
    apply (map_ne_zero (JFourier.asLaurent ℂ)).mpr nx
    exact eq_zero_of_zero_germ _ (by
      filter_upwards [eval, meromorphicOrderAt_eq_top_iff.mp h] with q he hz
      simpa only [hz] using he)
  obtain ⟨V,hV,v₀,appear⟩ := (meromorphicOrderAt_ne_top_iff mer).mp nz
  let b := (meromorphicOrderAt Q 0).untop₀
  have ev : Q =ᶠ[𝓝[≠] 0] fun q ↦ q^b * V q := by simpa [b,smul_eq_mul] using appear
  have val : JFourier.asLaurent ℂ x = pack b (taylorAtZero V) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [eval, ev, taylor_eval hV, self_mem_nhdsWithin] with q he hq hv nq
    simpa only [hq,sub_self] using he.sub (pack_eval (b := b) (show q ≠ 0 from nq) hv)
  obtain ⟨u,v,c,nc,rat⟩ := rational_cross hG
  have same : pack (b+u) (taylorAtZero V) = pack v (C (c:ℂ)* map (Rat.castHom ℂ) G) := by
    rw [val] at rat
    rw [← rat]
    dsimp only [pack]
    rw [mul_right_comm,HahnSeries.single_mul_single,one_mul]
  have cc (f : ℂ → ℂ) : constantCoeff (taylorAtZero f) = f 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [taylorAtZero]
  have nc' : (c:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr nc
  have co : constantCoeff (C (c:ℂ) * map (Rat.castHom ℂ) G) = c := by
    rw [map_mul,constantCoeff_C]; change (c:ℂ) * Rat.castHom ℂ (constantCoeff G) = _; rw [hG.1,map_one,mul_one]
  obtain ⟨_,ss⟩ := pack_unique (by rw [cc]; exact v₀) (by rw [co]; exact nc') same
  have v0 : V 0 = (c:ℂ) := (cc V).symm.trans ((congrArg constantCoeff ss).trans co)
  let U := (fun _ : ℂ ↦ (c:ℂ)⁻¹) * V
  have scale : taylorAtZero (fun _ : ℂ ↦ (c:ℂ)⁻¹) = C (c:ℂ)⁻¹ := by
    ext n; cases n <;> simp [taylorAtZero,iteratedDeriv_const,coeff_C]
  refine ⟨b,c,U,nc,analyticAt_const.mul hV, by simp [U,v0,nc'],?_,?_⟩
  · rw [show taylorAtZero U = _ from taylorAtZero_mul analyticAt_const hV,scale,ss,← mul_assoc,← map_mul,inv_mul_cancel₀ nc',map_one,one_mul]
  · filter_upwards [ev] with q eqn
    rw [eqn]
    dsimp [U]
    field_simp

/-- Normalize the analytic Laurent expansion of a plane fraction representing
x. The leading coefficient is rational and the Taylor series of the analytic
unit is precisely the same G used for p-adic bounds. -/
theorem rational_plane_cusp {N : ℕ} (hn : 0 < N) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G) (A B : ℂ[X][X])
    (bn : polySeries hn B ≠ 0) (rep : JFourier.asLaurent ℂ x.val = polySeries hn A / polySeries hn B) :
    ∃ (b : ℤ) (c : ℚ) (U : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
      taylorAtZero U = map (Rat.castHom ℂ) G ∧
      (fun q ↦ evaluateOnGammaZero hn A (invPoint q) / evaluateOnGammaZero hn B (invPoint q))
        =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q := by
  let Q := fun q ↦ evaluateOnGammaZero hn A (invPoint q) / evaluateOnGammaZero hn B (invPoint q)
  have zn : JFourier.asLaurent ℂ x.val ≠ 0 := (map_ne_zero (JFourier.asLaurent ℂ)).mpr nx
  have an : polySeries hn A ≠ 0 := by intro e; exact zn (by simp [rep,e])
  have mer : MeromorphicAt Q 0 := (polynomial_cusp_meromorphic hn A).div (polynomial_cusp_meromorphic hn B)
  have nz : meromorphicOrderAt Q 0 ≠ ⊤ := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero mer).mpr
    (by filter_upwards [near_poly_ne hn A an, near_poly_ne hn B bn] with q ha hb; exact div_ne_zero ha hb)
  obtain ⟨V,hV,v₀,appear⟩ := (meromorphicOrderAt_ne_top_iff mer).mp nz
  let b := (meromorphicOrderAt Q 0).untop₀
  have ev : Q =ᶠ[𝓝[≠] 0] fun q ↦ q^b * V q := by simpa [b,smul_eq_mul] using appear
  have cross : pack b (taylorAtZero V) * polySeries hn B = polySeries hn A := by
    apply sub_eq_zero.mp
    apply eq_zero_of_zero_germ
    filter_upwards [taylor_eval hV,ev,near_poly hn A,near_poly hn B,near_poly_ne hn B bn,self_mem_nhdsWithin]
      with q tv value ea eb nb qn
    have eval := ((pack_eval (b := b) qn tv).mul qn eb).sub ea
    rw [← value,show Q q * evaluateOnGammaZero hn B (invPoint q) = _ from div_mul_cancel₀ _ nb,sub_self] at eval
    exact eval
  have val : JFourier.asLaurent ℂ x.val = pack b (taylorAtZero V) := rep.trans ((eq_div_iff bn).mpr cross).symm
  apply hG.of_cusp_evaluation nx mer
  rw [val]
  filter_upwards [ev,taylor_eval hV,self_mem_nhdsWithin] with q eqn hv nq
  rw [eqn]
  exact pack_eval nq hv

open ComplexFourier FourierBaseChange GlobalTate
attribute [local instance] FourierBaseChange.planeAlgebra GlobalTate.polyAlg GlobalTate.ratAlg
  GlobalTate.scalarTower GlobalTate.finiteField GlobalTate.separable

/-- One and the same representative realizes the algebraic function at every
complex point, admits both meromorphic radicals, and has the asserted normalized
rational Taylor series at the distinguished cusp. -/
theorem roots_and_rational_cusp {N : ℕ} (hn : 0 < N) (x : IntegralFourier.jField N) (nx : x.val ≠ 0)
    (G : PowerSeries ℚ) (hG : RationalExpansion x.val G)
    (n r : ℕ) (pos : 0 < n) (div : FourierDivisor.OrdersDivisible hn.ne' x n) :
    ∃ F : ℂ → ℂ, ∃ mer : MeromorphicOn F {z | 0 < z.im},
      (∀ z : ℍ, rationalRealization hn z (FourierDivisor.function hn.ne' x) =
        DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos)) ∧
      LargePrime.AnalyticRoot n F ∧ LargePrime.AnalyticRoot n (LargePrime.quotientOfTranslate r F) ∧
      ∃ (A B : ℂ[X][X]) (b : ℤ) (c : ℚ) (U : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ U 0 ∧ U 0 = 1 ∧
        taylorAtZero U = map (Rat.castHom ℂ) G ∧
        (∀ z : ℍ, F z = evaluateOnGammaZero hn A z / evaluateOnGammaZero hn B z) ∧
        (fun q ↦ F (Periodic.invQParam 1 q)) =ᶠ[𝓝[≠] 0] fun q ↦ q^b * (c:ℂ) * U q := by
  let ext := FourierGalois.rationalInclusion ℂ N hn.ne' (FourierDivisor.function hn.ne' x)
  let _ := plane_fractionField ℂ N hn.ne'
  obtain ⟨a,b,hb,frac⟩ := IsFractionRing.div_surjective (plane ℂ N hn.ne') ext
  obtain ⟨A,rfl⟩ := polynomial_surjective hn a
  obtain ⟨B,rfl⟩ := polynomial_surjective hn b
  have regular (P : ℂ[X][X]) : planeFunction hn (polynomial hn P) = evaluateOnGammaZero hn P := by
    rw [planeFunction_polynomial]; rfl
  let f (P : ℂ[X][X]) := planeFunction hn (polynomial hn P) ∘ ofComplex
  let F := f A / f B
  have mer : MeromorphicOn F {z | 0 < z.im} := fun z hz ↦
    (planeAnalytic hn ⟨z,hz⟩ _).meromorphicAt.div (planeAnalytic hn ⟨z,hz⟩ _).meromorphicAt
  have repr (z : ℍ) : rationalRealization hn z (FourierDivisor.function hn.ne' x) =
      DiscCenter.germOf (z:ℂ) F (mer _ z.im_pos) := by
    change realization hn z ext = _
    rw [← frac,map_div₀,realization_regular,realization_regular]
    have ng := (map_ne_zero_iff _ (planeGerm_injective hn z)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    apply (div_eq_iff ng).mpr
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    have ev : ∀ᶠ w in 𝓝[≠] (z:ℂ), f B w ≠ 0 := by
      apply (planeAnalytic hn z _).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      intro zero
      exact ng (Subtype.ext (Germ.coe_eq.mpr zero))
    filter_upwards [ev] with w h
    exact (div_mul_cancel₀ (f A w) h).symm
  obtain ⟨root,tr⟩ := roots_of_representative hn x nx F mer repr n r pos div
  have val (P : ℂ[X][X]) : (polynomial hn P).val = polySeries hn P := polynomial_val hn P
  have bn : polySeries hn B ≠ 0 := fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    (Subtype.ext ((val B).trans h))
  have rep : JFourier.asLaurent ℂ x.val = polySeries hn A / polySeries hn B := by
    have e := congrArg Subtype.val frac.symm
    change coefficients ℂ (JFourier.asLaurent ℚ x.val) = (polynomial hn A).val / (polynomial hn B).val at e
    simpa only [coefficients_asLaurent,val] using e
  obtain ⟨t,c,U,cn,hU,U₀,series,cusp⟩ := rational_plane_cusp hn x nx G hG A B bn rep
  exact ⟨F,mer,repr,root,tr,A,B,t,c,U,cn,hU,U₀,series,
    fun z ↦ by simp [F,f,regular],by simpa only [F,Pi.div_apply,f,regular,comp_apply,invPoint] using cusp⟩

end OggCES.J0.PadicDisc

