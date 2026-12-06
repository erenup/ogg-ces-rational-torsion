import OggCES.EtaExpansion

/-! # Eta quotients at arbitrary rational cusps

An integral change of basis puts diag(d,1) γ in upper triangular form. This
expresses each dilated discriminant, at the cusp γ∞, in a common Fourier
coordinate for the principal congruence subgroup of level N. -/

section

noncomputable section

namespace OggCES.J0

open UpperHalfPlane Function
open scoped MatrixGroups BigOperators Real Manifold


structure CuspSplit (d : ℕ) (g : SL(2, ℤ)) where
  a : ℕ
  k : ℕ
  t : ℤ
  h : SL(2, ℤ)
  apos : 0 < a
  kpos : 0 < k
  a_eq : a = Int.gcd ((d : ℤ) * g 0 0) (g 1 0)
  ak : a * k = d
  x0 : (d : ℤ) * g 0 0 = h 0 0 * a
  y0 : g 1 0 = h 1 0 * a
  x1 : (d : ℤ) * g 0 1 = h 0 0 * t + h 0 1 * k
  y1 : g 1 1 = h 1 0 * t + h 1 1 * k

theorem split_nonempty (d : ℕ) (hd : 0 < d) (g : SL(2, ℤ)) :
    Nonempty (CuspSplit d g) := by
  let x := (d : ℤ) * g 0 0
  let y := g 1 0
  let v := (d : ℤ) * g 0 1
  let w := g 1 1
  let a := x.gcd y
  let l := x.gcdA y
  let m := x.gcdB y
  have det : x*w - y*v = d := by
    have he := g.property
    rw [Matrix.det_fin_two] at he
    dsimp [x,w,y,v]
    linear_combination (d : ℤ) * he
  obtain ⟨X,hX⟩ := Int.gcd_dvd_left x y
  obtain ⟨Y,hY⟩ := Int.gcd_dvd_right x y
  change x = (a : ℤ)*X at hX
  change y = (a : ℤ)*Y at hY
  have ha : a ≠ 0 := by
    intro hh
    rw [hh] at hX hY
    simp only [Nat.cast_zero, zero_mul] at hX hY
    rw [hX, hY] at det
    simp only [zero_mul, sub_zero] at det
    omega
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  have bez : X*l + Y*m = 1 := by
    apply mul_left_cancel₀ ha'
    have hbez := Int.gcd_eq_gcd_ab x y
    change (a : ℤ) = x*l + y*m at hbez
    rw [hX,hY] at hbez
    linear_combination -hbez
  let K := X*w - Y*v
  have hak : (a : ℤ)*K = d := by
    rw [hX,hY] at det
    dsimp [K]
    linear_combination det
  have hK : 0 < K := by
    have hh : 0 < (a : ℤ)*K := hak ▸ (by exact_mod_cast hd)
    exact pos_of_mul_pos_right hh (by positivity)
  let k := K.toNat
  have hk : (k : ℤ) = K := Int.toNat_of_nonneg hK.le
  let t := l*v + m*w
  let h : SL(2, ℤ) := ⟨!![X, -m; Y, l], by
    rw [Matrix.det_fin_two_of]
    linear_combination bez⟩
  refine ⟨⟨a, k, t, h, Nat.pos_of_ne_zero ha, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact_mod_cast (show (0 : ℤ) < k by rwa [hk])
  · exact_mod_cast (show (a : ℤ)*(k : ℤ) = d by rwa [hk])
  · change x = X * a
    rwa [mul_comm]
  · change y = Y * a
    rwa [mul_comm]
  · change v = X*t + -m*k
    rw [hk]
    dsimp [t,K]
    linear_combination -v*bez
  · change w = Y*t + l*k
    rw [hk]
    dsimp [t,K]
    linear_combination -w*bez

private theorem delta_transform_cusp (g : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (g • z) =
      ((g 1 0 : ℂ) * z + g 1 1) ^ (12 : ℤ) * ModularForm.discriminant z := by
  apply (ModularForm.slash_action_eq'_iff _ _ _ _).mp
  exact congrFun (SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
    ModularForm.discriminant_T_invariant g) z

def CuspSplit.arg {d : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g) (z : ℍ) : ℍ :=
  ⟨((s.a : ℂ)*z + s.t)/s.k, by
    have ha : (0 : ℝ) < s.a := by exact_mod_cast s.apos
    have hk : (0 : ℝ) < s.k := by exact_mod_cast s.kpos
    rw [← Complex.ofReal_natCast s.k, Complex.div_ofReal_im]
    simpa [Complex.mul_im] using div_pos (mul_pos ha z.im_pos) hk⟩

theorem CuspSplit.mobius {d : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g) (z : ℍ) :
    ((s.h • s.arg z : ℍ) : ℂ) = (d : ℂ)*((g • z : ℍ) : ℂ) ∧
      (s.h 1 0 : ℂ)*(s.arg z : ℂ) + s.h 1 1 = ((g 1 0 : ℂ)*z + g 1 1)/s.k := by
  have hk : (s.k : ℂ) ≠ 0 := by exact_mod_cast s.kpos.ne'
  have x0 : (d : ℂ) * g 0 0 = (s.h 0 0 : ℂ)*s.a := by exact_mod_cast s.x0
  have x1 : (d : ℂ) * g 0 1 = (s.h 0 0 : ℂ)*s.t + (s.h 0 1 : ℂ)*s.k := by exact_mod_cast s.x1
  have y0 : (g 1 0 : ℂ) = (s.h 1 0 : ℂ)*s.a := by exact_mod_cast s.y0
  have y1 : (g 1 1 : ℂ) = (s.h 1 0 : ℂ)*s.t + (s.h 1 1 : ℂ)*s.k := by exact_mod_cast s.y1
  have den : (s.h 1 0 : ℂ)*(s.arg z : ℂ) + s.h 1 1 = ((g 1 0 : ℂ)*z + g 1 1)/s.k := by
    change (s.h 1 0 : ℂ)*((s.a*z + s.t)/s.k) + s.h 1 1 = _
    field_simp
    linear_combination -(z : ℂ)*y0 - y1
  have num : (s.h 0 0 : ℂ)*(s.arg z : ℂ) + s.h 0 1 = (d : ℂ)*((g 0 0 : ℂ)*z + g 0 1)/s.k := by
    change (s.h 0 0 : ℂ)*((s.a*z + s.t)/s.k) + s.h 0 1 = _
    field_simp
    linear_combination -(z : ℂ)*x0 - x1
  have act : (↑(s.h • s.arg z) : ℂ) = (d : ℂ)*((g • z : ℍ) : ℂ) := by
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
    rw [num, den]
    field_simp
  exact ⟨act, den⟩

private theorem CuspSplit.delta {d : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g) (z : ℍ) :
    ModularForm.eta ((d : ℂ) * (g • z : ℍ)) ^ (24 : ℕ) =
      (((g 1 0 : ℂ)*z + g 1 1)/s.k) ^ (12 : ℤ) * ModularForm.discriminant (s.arg z) := by
  obtain ⟨act,den⟩ := s.mobius z
  have tr := delta_transform_cusp s.h (s.arg z)
  change ModularForm.eta (↑(s.h • s.arg z) : ℂ) ^ 24 = _ at tr
  rwa [act, den] at tr

/-- The exponent of the dilated discriminant at γ∞ in period W. -/
def dilatedCuspOrder (W d : ℕ) (g : SL(2,ℤ)) : ℕ :=
  W * (Int.gcd ((d : ℤ)*g 0 0) (g 1 0)) ^ 2 / d

theorem CuspSplit.exponent_mul {d W : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g)
    (period : (d : ℤ) ∣ (W : ℤ) * (g 1 0)^2) :
    dilatedCuspOrder W d g * s.k = W*s.a := by
  obtain ⟨j, hj⟩ := period
  let x := (d : ℤ) * g 0 0
  let y := g 1 0
  let l := x.gcdA y
  let m := x.gcdB y
  have bez : (s.a : ℤ) = (d : ℤ)*g 0 0*l + g 1 0*m := s.a_eq ▸ Int.gcd_eq_gcd_ab x y
  have dvd : (d : ℤ) ∣ (W : ℤ) * (s.a : ℤ)^2 := by
    use (W : ℤ) * ((d : ℤ) * (g 0 0*l)^2 + 2*(g 0 0*l)*(g 1 0*m)) + j * m^2
    rw [bez]
    linear_combination m^2 * hj
  have dvdN : d ∣ W*s.a^2 := by exact_mod_cast dvd
  have eqn : dilatedCuspOrder W d g * d = W*s.a^2 := by
    simpa only [dilatedCuspOrder, ← s.a_eq] using Nat.div_mul_cancel dvdN
  apply Nat.eq_of_mul_eq_mul_left s.apos
  calc
    s.a * (dilatedCuspOrder W d g * s.k) = dilatedCuspOrder W d g * (s.a*s.k) := by ring
    _ = W*s.a^2 := by rw [s.ak, eqn]
    _ = _ := by ring

theorem CuspSplit.q_arg {d W : ℕ} {g : SL(2,ℤ)} (s : CuspSplit d g)
    (period : (d : ℤ) ∣ (W : ℤ) * (g 1 0)^2) (hW : 0 < W) (z : ℍ) :
    Periodic.qParam 1 (s.arg z) = Periodic.qParam 1 ((s.t : ℂ)/s.k) * (Periodic.qParam W z)^dilatedCuspOrder W d g := by
  have hrel' : (dilatedCuspOrder W d g : ℂ) * s.k = (W : ℂ)*s.a := by
    exact_mod_cast s.exponent_mul period
  have hk : (s.k : ℂ) ≠ 0 := by exact_mod_cast s.kpos.ne'
  have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, CuspSplit.arg,
    Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  congr 1
  field_simp
  linear_combination -(z : ℂ) * hrel'

private theorem split_delta_at_cusp {d W : ℕ} (hd : 0 < d) (g : SL(2,ℤ))
    (period : (d : ℤ) ∣ (W : ℤ) * (g 1 0)^2) (hW : 0 < W) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ z : ℍ, ModularForm.eta ((d : ℂ) * (g • z : ℍ)) ^ (24 : ℕ) =
        (((g 1 0 : ℂ)*z + g 1 1) ^ (12 : ℤ)) * (Periodic.qParam W z)^dilatedCuspOrder W d g * U (Periodic.qParam W z) := by
  obtain ⟨s⟩ := split_nonempty d hd g
  let c := Periodic.qParam 1 ((s.t : ℂ)/s.k)
  let M := dilatedCuspOrder W d g
  have hm : M ≠ 0 := by
    intro hz
    have h := s.exponent_mul period
    change M * s.k = W*s.a at h
    rw [hz, zero_mul] at h
    exact (Nat.mul_ne_zero hW.ne' s.apos.ne') h.symm
  let U (q : ℂ) := (s.k : ℂ) ^ (-12 : ℤ) * c * (eulerUnit (c*q^M))^24
  have hE : AnalyticAt ℂ eulerUnit 0 :=
    ModularForm.differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
  have hz : c*(0:ℂ)^M = 0 := by simp [hm]
  have hc : c ≠ 0 := Periodic.qParam_ne_zero _
  have hk : (s.k : ℂ) ≠ 0 := by exact_mod_cast s.kpos.ne'
  refine ⟨U, ?_, ?_, ?_⟩
  · have he : AnalyticAt ℂ eulerUnit (c*(0 : ℂ)^M) := by simpa only [hz] using hE
    have hh := he.comp (f := fun q : ℂ ↦ c*q^M) (by fun_prop)
    exact analyticAt_const.mul (hh.pow 24)
  · simp [U, hm, hc, hk]
  · intro z
    rw [s.delta, ModularForm.discriminant_eq_q_prod]
    have hprod := (ModularForm.multipliableLocallyUniformlyOn_eta.multipliable
      (s.arg z).coe_im_pos).tprod_pow 24
    rw [hprod]
    change _ * (Periodic.qParam 1 (s.arg z) * (eulerUnit (Periodic.qParam 1 (s.arg z)))^24) = _
    rw [s.q_arg period hW]
    dsimp only [U,c,M]
    rw [div_zpow, zpow_neg]
    ring

/-- Order of the eta product with exponents 24a(d) in the width-W parameter. -/
def etaCuspOrder (W N : ℕ) (a : ℕ → ℤ) (g : SL(2,ℤ)) : ℤ :=
  ∑ d ∈ N.divisors, (dilatedCuspOrder W d g : ℤ)*a d

open Filter
open scoped Topology

/-- At any cusp γ∞ and any positive period W with N ∣ Wc², the complex
weight-zero eta quotient with exponents 24a(d) has a meromorphic germ.
The formula gives the exact order, allowing zeros and poles. -/
theorem etaProduct_order_at_cusp (N W : ℕ) (hW : 0 < W) (g : SL(2,ℤ)) (a : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, a d = 0) (period : (N : ℤ) ∣ (W : ℤ)*(g 1 0)^2) :
    let F := cuspFunction W (fun z : ℍ ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = etaCuspOrder W N a g := by
  classical
  let F := cuspFunction W (fun z : ℍ ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
  change MeromorphicAt F 0 ∧ _
  have each (d : ℕ) (hd : d ∈ N.divisors) := split_delta_at_cusp (Nat.pos_of_mem_divisors hd) g
    ((Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hd).1).trans period) hW
  choose! U hA hU hFactor using each
  let V (q : ℂ) := ∏ d ∈ N.divisors, U d q ^ a d
  have hol : AnalyticAt ℂ V 0 := Finset.analyticAt_fun_prod _ fun d hd ↦
    (hA d hd).fun_zpow (hU d hd)
  have nz : V 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun d hd ↦ zpow_ne_zero _ (hU d hd))
  have equation (z : ℍ) :
      etaProduct N (fun d ↦ 24*a d) (g • z) = (Periodic.qParam W z)^etaCuspOrder W N a g * V (Periodic.qParam W z) := by
    let j := ((g 1 0 : ℂ)*z + g 1 1) ^ (12 : ℤ)
    have hj : j ≠ 0 := zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero g z)
    have e (d : ℕ) (hd : d ∈ N.divisors) :
        ModularForm.eta ((d : ℂ) * (g • z : ℍ)) ^ (24*a d) =
          j ^ a d * ((Periodic.qParam W z) ^ ((dilatedCuspOrder W d g : ℤ)*a d)) * U d (Periodic.qParam W z)^a d := by
      rw [zpow_mul, zpow_mul]
      simpa [j, mul_zpow] using congrArg (fun t : ℂ ↦ t ^ a d) (hFactor d hd z)
    unfold etaProduct
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← zpow_sum_eq_prod _ _ _ hj, weight, zpow_zero, one_mul,
      ← zpow_sum_eq_prod _ _ _ (Periodic.qParam_ne_zero _)]
    rfl
  have germ : ∀ᶠ q : ℂ in 𝓝[≠] 0, F q = (q - 0)^etaCuspOrder W N a g • V q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
    have hq0 : q ≠ 0 := hq₀
    have hWr : (0 : ℝ) < W := by exact_mod_cast hW
    have hz := Periodic.im_invQParam_pos_of_norm_lt_one hWr (mem_ball_zero_iff.mp hq) hq0
    let z : ℍ := ⟨Periodic.invQParam W q, hz⟩
    have hval : F q = etaProduct N (fun d ↦ 24*a d) (g • z) := by
      simpa [F, z, ofComplex_apply_of_im_pos hz] using!
        Periodic.cuspFunction_eq_of_nonzero (W : ℝ)
          ((fun z : ℍ ↦ etaProduct N (fun d ↦ 24*a d) (g • z)) ∘ ofComplex) hq0
    rw [hval, equation]
    simp [z, Periodic.qParam_right_inv hWr.ne' hq0]
  have hmer := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
    ⟨_, V, hol, germ⟩
  exact ⟨hmer, (meromorphicOrderAt_eq_int_iff hmer).mpr ⟨_, hol, nz, germ⟩⟩

/-- The standard gcd formula for the order of Δ(dz) in a cusp coordinate. -/
theorem dilatedCuspOrder_eq_gcd (W d : ℕ) (hd : 0 < d) (g : SL(2,ℤ)) :
    dilatedCuspOrder W d g = W * (d.gcd (g 1 0).natAbs)^2 / d := by
  have hgcd : Int.gcd ((d : ℤ)*g 0 0) (g 1 0) = d.gcd (g 1 0).natAbs := by
    obtain ⟨s⟩ := split_nonempty d hd g
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · rw [← s.a_eq]
        exact ⟨s.k, s.ak.symm⟩
      · exact Nat.gcd_dvd_right _ _
    · rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _)
  simp only [dilatedCuspOrder,hgcd]

/-- Width of γ∞ for Γ₀(N). Its characterization by powers of T is proved below. -/
def gammaZeroCuspWidth (N : ℕ) (g : SL(2,ℤ)) : ℕ := N / N.gcd ((g 1 0).natAbs^2)

private theorem period_iff_width_dvd (N W : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) :
    ((N : ℤ) ∣ (W : ℤ)*(g 1 0)^2) ↔ gammaZeroCuspWidth N g ∣ W := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    Int.natAbs_natCast, ← Nat.dvd_mul_gcd_iff_dvd_mul]
  let G := N.gcd ((g 1 0).natAbs^2)
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hN
  change (N ∣ W*G) ↔ N/G ∣ W
  calc
    _ ↔ (N/G)*G ∣ W*G := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    _ ↔ _ := Nat.mul_dvd_mul_iff_right hG

/-- The translation T^W, transported to γ∞, belongs to Γ₀(N) exactly when
the proposed width divides W. -/
theorem cusp_translation_mem_iff (N W : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) :
    g * ModularGroup.T ^ (W : ℤ) * g⁻¹ ∈ CongruenceSubgroup.Gamma0 N ↔
      gammaZeroCuspWidth N g ∣ W := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, ← period_iff_width_dvd N W hN]
  have mat : (g * ModularGroup.T ^ (W : ℤ) * g⁻¹) 1 0 = -((W : ℤ) * (g 1 0)^2) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_inv]
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [mat, dvd_neg]

/-- Exact order at every Γ₀(N) cusp, in the least positive integral period
at that cusp. -/
theorem etaProduct_order_at_gammaZero_cusp (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) (a : ℕ → ℤ)
    (weight : ∑ d ∈ N.divisors, a d = 0) :
    let W := gammaZeroCuspWidth N g
    let F := cuspFunction W (fun z : ℍ ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
    MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = etaCuspOrder W N a g := by
  have hg := Nat.gcd_pos_of_pos_left ((g 1 0).natAbs^2) hN
  have hw : 0 < gammaZeroCuspWidth N g :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left ..)) hg
  exact etaProduct_order_at_cusp N _ hw g a weight ((period_iff_width_dvd N _ hN g).2 dvd_rfl)

/-- Analytic realization of the gcd patterns in Lemma E(a). The same eta
quotient is holomorphic and nonzero on ℍ, Γ₀(N)-invariant and meromorphic at
every cusp, with the prescribed Euler exponents modulo ℓ. -/
theorem exists_etaProduct_with_prescribed_pattern
    (N ℓ : ℕ) (hN : 0 < N) (hp : ℓ.Prime) (hℓ : 5 ≤ ℓ)
    (ε : ℕ → ZMod ℓ) (hε : ε N = 0) :
    ∃ (a : ℕ → ℤ) (b : ℤ),
      let r := fun d ↦ 24*a d
      LigozatConditions N r ∧
      (∀ n, ((etaExponent N r n : ℤ) : ZMod ℓ) = ε (n.gcd N)) ∧
      MDiff (etaProduct N r) ∧
      (∀ z : ℍ, etaProduct N r z ≠ 0) ∧
      (∀ g : SL(2,ℤ), g ∈ CongruenceSubgroup.Gamma0 N → ∀ z : ℍ, etaProduct N r (g • z) = etaProduct N r z) ∧
      (∀ z : ℍ, HasProd (fun n : ℕ ↦ (1 - (Periodic.qParam 1 z)^(n+1))^etaExponent N r (n+1))
        (etaProduct N r z / (Periodic.qParam 1 z)^b)) ∧
      (∀ g : SL(2,ℤ), let W := gammaZeroCuspWidth N g
        let F := cuspFunction W (fun z : ℍ ↦ etaProduct N r (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = etaCuspOrder W N a g) := by
  obtain ⟨r, cond, hdvd, pattern⟩ := etaExponents_realize_gcd_pattern N ℓ hN hp hℓ ε hε
  choose a ha using hdvd
  have heq : r = fun d ↦ 24*a d := funext ha
  obtain ⟨b, hb⟩ := cond.at_infinity
  have hw : ∑ d ∈ N.divisors, a d = 0 := by
    have hh := cond.weight_zero
    simp only [ha, ← Finset.mul_sum] at hh
    omega
  refine ⟨a, b, ?_⟩
  dsimp only
  rw [← heq]
  exact ⟨cond, pattern, etaProduct_holomorphic N r, etaProduct_ne_zero N r,
    etaProduct_invariant N r cond.weight_zero (fun d ↦ ⟨a d, ha d⟩),
    etaProduct_normalized_hasProd N r b hb,
    fun g ↦ heq ▸ etaProduct_order_at_gammaZero_cusp N hN g a hw⟩

end OggCES.J0
