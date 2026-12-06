import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.NumberTheory.ModularForms.Identities

section

noncomputable section

open Complex UpperHalfPlane ModularForm EisensteinSeries CongruenceSubgroup Filter Set
open Matrix hiding zpow_neg
open scoped MatrixGroups Manifold Topology UpperHalfPlane
namespace OggCES.J0.ResidueEisenstein

variable {N : ℕ}

/-- The full lattice in a prescribed residue class, including imprimitive pairs. -/
def lattice (a : Fin 2 → ZMod N) := {v : Fin 2 → ℤ | (↑) ∘ v = a}

/-- An absolutely convergent weight-three lattice sum for a marked residue class. -/
def series (a : Fin 2 → ZMod N) (z : ℍ) : ℂ :=
  ∑' x : lattice a, eisSummand 3 x z

private lemma mem_mul {v : Fin 2 → ℤ} {a : Fin 2 → ZMod N} (hv : v ∈ lattice a)
    (γ : SL(2, ℤ)) : v ᵥ* γ ∈ lattice (a ᵥ* γ) := by
  have h0 : (v 0 : ZMod N) = a 0 := congrFun hv 0
  have h1 : (v 1 : ZMod N) = a 1 := congrFun hv 1
  ext i
  simp [Function.comp_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h0, h1]

set_option backward.isDefEq.respectTransparency false in
private def mulEquiv (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    lattice a ≃ lattice (a ᵥ* γ) where
  toFun v := ⟨v.val ᵥ* γ, mem_mul v.property γ⟩
  invFun v := ⟨v.val ᵥ* ↑(γ⁻¹), by
    have h := mem_mul v.property γ⁻¹
    let ρ := SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (n := Fin 2)
    have hh : (ρ γ).val * (ρ γ⁻¹).val = 1 := by
      change (ρ γ * ρ γ⁻¹).val = 1
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [vecMul_vecMul, hh, vecMul_one] at h
    exact h⟩
  left_inv v := by
    apply Subtype.ext
    change (v.val ᵥ* γ.val) ᵥ* γ⁻¹.val = _
    have h : γ.val * γ⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    rw [vecMul_vecMul, h, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.val ᵥ* γ⁻¹.val) ᵥ* γ.val = _
    have h : γ⁻¹.val * γ.val = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    rw [vecMul_vecMul, h, vecMul_one]

theorem slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    series a ∣[(3 : ℤ)] γ = series (a ᵥ* γ) := by
  ext1 z
  simp_rw [SL_slash_apply, zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    series, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ (3 : ℤ))]
  congr 1
  exact (mulEquiv a γ).tsum_eq (eisSummand 3 · z)

def invariant (a : Fin 2 → ZMod N) : SlashInvariantForm (Gamma N) 3 where
  toFun := series a
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, slash, Gamma_mem'.mp hA]

private lemma locallyUniform (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (lattice a)) ↦ (∑ x ∈ s, eisSummand 3 x ·))
      (series a) Filter.atTop := by
  have p_sum : Summable fun x : lattice a ↦ ‖x.val‖ ^ (-(3 : ℤ)) := by
    exact_mod_cast (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).subtype (· ∈ lattice a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := p_sum.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-(3 : ℝ)))
    (fun p z hz ↦ ?_)).mono HABK
  simpa only [eisSummand, one_div, ← zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg, Int.cast_ofNat] using summand_bound_of_mem_verticalStrip
      (by norm_num : (0 : ℝ) ≤ 3) p hB hz

theorem mdiff (a : Fin 2 → ZMod N) : MDiff (series a) := by
  have lc : TendstoLocallyUniformlyOn (fun (s : Finset (lattice a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand 3 x z)) (↑ₕ(series a))
          Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simpa only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ] using locallyUniform a
    · exact fun _ _ ↦ Set.mem_univ _
  intro τ
  suffices h : DifferentiableAt ℂ (↑ₕ(series a)) τ.coe by
    have onUpper : series a = fun z : ℍ ↦ (↑ₕ(series a)) (z : ℂ) :=
      funext fun z ↦ (comp_ofComplex (series a) z).symm
    rw [onUpper]
    exact h.mdifferentiableAt.comp τ τ.mdifferentiable_coe
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos)
  exact lc.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

theorem bounded [NeZero N] (a : Fin 2 → ZMod N) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (series a ∣[(3 : ℤ)] A) := by
  rw [isBoundedAtImInfty_iff, slash]
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-(3 : ℤ)) * ‖x‖ ^ (-(3 : ℤ)), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N)
  change ‖invariant (a ᵥ* A) z‖ ≤ _
  rw [← SlashInvariantForm.T_zpow_width_invariant N 3 n (invariant (a ᵥ* A)) z]
  change ‖∑' x : lattice (a ᵥ* A), eisSummand 3 x _‖ ≤ _
  apply (norm_tsum_le_tsum_norm ((summable_norm_eisSummand (by decide : (3:ℤ) ≤ 3) _).subtype _)).trans
  apply (Summable.tsum_subtype_le (fun x : Fin 2 → ℤ ↦ ‖eisSummand 3 x _‖) _ (fun _ ↦ norm_nonneg _)
    (summable_norm_eisSummand (by decide) _)).trans
  refine (summable_norm_eisSummand (by decide : (3:ℤ) ≤ 3) _).tsum_le_tsum (fun x ↦ ?_) ?_
  · simp_rw [eisSummand, norm_zpow]
    exact_mod_cast summand_bound_of_mem_verticalStrip (by norm_num : (0:ℝ) ≤ 3) x two_pos
      (verticalStrip_anti_right N hz hn)
  · exact_mod_cast (summable_one_div_norm_rpow (by norm_num : (2:ℝ) < 3)).mul_left <|
      r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-(3 : ℝ))

/-- The full residue-class Eisenstein series as a holomorphic modular form. -/
def form [NeZero N] (a : Fin 2 → ZMod N) : ModularForm Γ(N) 3 where
  toFun := series a
  slash_action_eq' := (invariant a).slash_action_eq'
  holo' := mdiff a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ bounded a γ


variable (N : ℕ) [NeZero N]

private def firstClass : Fin 2 → ZMod N := ![1, 0]

private abbrev rows := {c : ℤ // (c : ZMod N) = 1}

private def rowEquiv : lattice (firstClass N) ≃ (rows N × ℤ) where
  toFun v := (⟨v.val 0, congrFun v.property 0⟩, v.val 1 / N)
  invFun v := ⟨![v.1.val, N * v.2], by
    ext i
    fin_cases i <;> simp [firstClass, Function.comp_apply, v.1.property]⟩
  left_inv v := by
    apply Subtype.ext
    have hd : (N : ℤ) ∣ v.val 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun v.property 1)
    ext i
    fin_cases i <;> simp [Int.mul_ediv_cancel' hd]
  right_inv v := by
    ext <;> simp [NeZero.ne N]

def row (c : ℤ) (z : ℍ) : ℂ :=
  ∑' j : ℤ, ((c : ℂ) * z + (N : ℂ) * j) ^ (-(3 : ℤ))

private theorem reindex (z : ℍ) :
    series (firstClass N) z = ∑' c : rows N, row N c z := by
  let f := fun v : lattice (firstClass N) ↦ eisSummand 3 v.val z
  have h := ((summable_eisSummand (by decide : 3 ≤ 3) z).subtype (· ∈ lattice (firstClass N)))
  have sp : Summable (fun v : rows N × ℤ ↦ f ((rowEquiv N).symm v)) :=
    (rowEquiv N).symm.summable_iff.mpr h
  change ∑' v, f v = _
  rw [← (rowEquiv N).symm.tsum_eq f, sp.tsum_prod]
  refine tsum_congr fun c ↦ tsum_congr fun j ↦ ?_
  simp [f, rowEquiv, eisSummand]

def scale : ℂ := ((-2 * Real.pi * Complex.I) ^ 3 / 2) / (N : ℂ) ^ 3

private theorem scale_ne_zero : scale N ≠ 0 := by
  simp [scale, Real.pi_ne_zero, Complex.I_ne_zero, NeZero.ne N]

private lemma positive_row (c : ℕ+) (z : ℍ) :
    row N c z = scale N * ∑' t : ℕ+, (t : ℂ)^2 *
      Function.Periodic.qParam (N : ℝ) z ^ ((c:ℕ)*(t:ℕ)) := by
  let u : ℍ := ⟨((c:ℝ)/(N:ℝ):ℝ) * (z:ℂ), by
    simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
    exact mul_pos (div_pos (by exact_mod_cast c.property) (by exact_mod_cast NeZero.pos N)) z.im_pos⟩
  have hc : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have changeRow (j:ℤ) : ((c : ℂ) * z + (N : ℂ) * j) ^ (-(3 : ℤ)) =
      ((N : ℂ)^3)⁻¹ * (1 / ((u:ℂ) + j)^3) := by
    have eq : (c : ℂ) * z + (N : ℂ) * j = (N : ℂ) * ((u:ℂ)+j) := by
      dsimp [u]; push_cast; field_simp
    rw [eq]
    simp [mul_pow, zpow_neg, one_div, mul_comm]
  have expEq (t : ℕ+) : Complex.exp (2 * Real.pi * Complex.I * u) ^ (t:ℕ) =
      Function.Periodic.qParam (N:ℝ) z ^ ((c:ℕ)*(t:ℕ)) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    dsimp [u]
    push_cast
    congr 1
    ring
  simp only [row, Int.cast_natCast, changeRow, tsum_mul_left,
    EisensteinSeries.qExpansion_identity_pnat (k:=2) (by decide) u, expEq]
  norm_num [scale, div_eq_mul_inv]
  ring

omit [NeZero N] in
private lemma negative_row (c : ℤ) (z : ℍ) : row N (-c) z = -row N c z := by
  rw [row, ← tsum_comp_neg, row, ← tsum_neg]
  refine tsum_congr fun j ↦ ?_
  simp only [Int.cast_neg, neg_mul, mul_neg]
  rw [show -(↑c * (z:ℂ)) + -(↑N * ↑j) = -(↑c * (z:ℂ) + ↑N * ↑j) by ring]
  rw [zpow_neg, zpow_neg, ← inv_neg, _root_.inv_inj]
  exact Odd.neg_pow (by decide : Odd (3:ℕ)) _

def marked (c : ℤ) : ℤ := if (c : ZMod N) = 1 then 1 else 0

/-- The sign of a positive row in the two opposite marked residue classes. -/
def weight (c : ℕ) : ℤ := marked N c - marked N (-(c:ℤ))

/-- A signed sum over factorizations of the Fourier index. -/
def coefficient (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisorsAntidiagonal, weight N d.1 * (d.2 : ℤ)^2

private theorem marked_rows (z : ℍ) :
    series (firstClass N) z = ∑' c : ℕ+, (weight N c : ℂ) * row N c z := by
  have inject : Function.Injective (fun v : ℤ × ℤ ↦ (v.1, (N:ℤ) * v.2)) := by
    intro x y eq
    have h1 := congrArg Prod.fst eq
    refine Prod.ext (show x.1 = y.1 from h1) ?_
    have h := congrArg Prod.snd eq
    exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne N : (N:ℤ) ≠ 0) h
  have hs : Summable fun c : ℤ ↦ row N c z := by
    have h := (summable_prod_eisSummand (by decide : 3 ≤ 3) z).comp_injective inject
    have h' : Summable fun v : ℤ × ℤ ↦ ((v.1:ℂ)*z + (N:ℂ)*v.2)^(-(3:ℤ)) := by
      simpa [eisSummand, Function.comp_def] using h
    exact h'.prod
  let S := {c : ℤ | (c : ZMod N) = 1}
  let f := S.indicator (fun c ↦ row N c z)
  have sf : Summable f := hs.indicator S
  have f_eq (n : ℤ) : f n = (marked N n : ℂ) * row N n z := by
    by_cases h : (n : ZMod N) = 1 <;> simp [f, S, marked, h]
  have zero : f 0 = 0 := by
    have h := negative_row N 0 z
    simp only [neg_zero] at h
    have e : row N 0 z = 0 := by linear_combination (norm := ring_nf) h / 2
    rw [f_eq, e, mul_zero]
  rw [reindex]
  change (∑' c : S, row N c z) = _
  rw [tsum_subtype S (fun c ↦ row N c z), show S.indicator (fun c ↦ row N c z) = f from rfl,
    tsum_int_eq_zero_add_tsum_pnat sf, zero, zero_add]
  have s1 : Summable fun n : ℕ+ ↦ f n := (summable_int_iff_summable_nat_and_neg.mp sf).1.subtype _
  have s2 : Summable fun n : ℕ+ ↦ f (-n) := (summable_int_iff_summable_nat_and_neg.mp sf).2.subtype _
  rw [← s1.tsum_add s2]
  refine tsum_congr fun n ↦ ?_
  rw [f_eq, f_eq, negative_row]
  simp [weight, sub_eq_add_neg, add_mul]

omit [NeZero N] in
private theorem filtered_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun d : ℕ+ × ℕ+ ↦ (weight N d.1 : ℂ) * (d.2:ℂ)^2 * q ^ ((d.1:ℕ)*(d.2:ℕ)) := by
  refine Summable.of_norm_bounded (summable_prod_mul_pow 2 (r := ‖q‖)
    (by simpa using hq)) (fun d ↦ ?_)
  have hw : ‖(weight N d.1 : ℂ)‖ ≤ 1 := by
    unfold weight marked
    split_ifs <;> norm_num
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  have hp := mul_le_mul_of_nonneg_right hw (show 0 ≤ (d.2:ℝ)^2 by positivity)
  simpa using mul_le_mul_of_nonneg_right hp (pow_nonneg (norm_nonneg q) ((d.1:ℕ)*(d.2:ℕ)))

omit [NeZero N] in
private theorem regroup (q : ℂ) (hq : ‖q‖ < 1) :
    (Summable fun n : ℕ+ ↦ (coefficient N n : ℂ) * q^(n:ℕ)) ∧
    ∑' d : ℕ+ × ℕ+, (weight N d.1 : ℂ) * (d.2:ℂ)^2 * q ^ ((d.1:ℕ)*(d.2:ℕ)) =
    ∑' n : ℕ+, (coefficient N n : ℂ) * q^(n:ℕ) := by
  let f := fun d : ℕ+ × ℕ+ ↦ (weight N d.1 : ℂ) * (d.2:ℂ)^2 * q ^ ((d.1:ℕ)*(d.2:ℕ))
  have h : Summable (fun x ↦ f (sigmaAntidiagonalEquivProd x)) := sigmaAntidiagonalEquivProd.summable_iff.mpr (filtered_summable N q hq)
  suffices per : ∀ n : ℕ+, (∑' d, f (sigmaAntidiagonalEquivProd ⟨n,d⟩)) = (coefficient N n : ℂ) * q^(n:ℕ) by
    refine ⟨h.sigma.congr per, ?_⟩
    change ∑' d, f d = _
    rw [← sigmaAntidiagonalEquivProd.tsum_eq f, h.tsum_sigma]
    exact tsum_congr per
  intro n
  simp only [tsum_fintype, Finset.univ_eq_attach, coefficient, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Finset.sum_mul]
  rw [← (n:ℕ).divisorsAntidiagonal.sum_attach]
  apply Finset.sum_congr rfl
  intro d _
  let a : ℂ := (weight N d.val.1 : ℂ) * (d.val.2 : ℂ) ^ 2
  change a * q ^ (d.val.1 * d.val.2) = a * q ^ n.val
  exact congrArg (fun k : ℕ ↦ a * q ^ k) (Nat.mem_divisorsAntidiagonal.mp d.property).1

/-- Integer Fourier expansion of the actual odd lattice form at its marked cusp. -/
theorem expansion (z : ℍ) : series (![1,0] : Fin 2 → ZMod N) z =
    scale N * ∑' n : ℕ+, (coefficient N n : ℂ) * Function.Periodic.qParam (N : ℝ) z ^ (n:ℕ) := by
  let q := Function.Periodic.qParam (N:ℝ) z
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast NeZero.pos N) z.im_pos
  rw [← (regroup N q hq).2, (filtered_summable N q hq).tsum_prod, ← tsum_mul_left]
  rw [← show firstClass N = ![1,0] from rfl, marked_rows]
  refine tsum_congr fun c ↦ ?_
  rw [positive_row, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  ring


/-- This residue series has an integer normalization at the chosen cusp. -/
def normalized : ModularForm Γ(N) 3 := (scale N)⁻¹ • form (![1,0] : Fin 2 → ZMod N)

omit [NeZero N] in
@[simp] theorem coefficient_zero : coefficient N 0 = 0 := by simp [coefficient]

omit [NeZero N] in
theorem coefficient_one (hN : 2 < N) : coefficient N 1 = 1 := by
  let _ : Fact (2<N) := ⟨hN⟩
  simp [coefficient, weight, marked, ZMod.neg_one_ne_one]

theorem qExpansion_normalized (n : ℕ) :
    (qExpansion (N : ℝ) (normalized N)).coeff n = coefficient N n := by
  apply Eq.symm
  apply ModularFormClass.qExpansion_coeff_unique (c := fun i ↦ (coefficient N i : ℂ))
    (by exact_mod_cast NeZero.pos N) (by simp)
  intro z
  let q := Function.Periodic.qParam (N:ℝ) z
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one (by exact_mod_cast NeZero.pos N) z.im_pos
  have full : HasSum (fun i : ℕ ↦ (coefficient N i : ℂ) * q^i)
      (∑' i : ℕ+, (coefficient N i : ℂ) * q^(i:ℕ)) := by
    simpa using ((hasSum_pnat_iff (f := fun i : ℕ ↦ (coefficient N i : ℂ)*q^i)).mp
      (regroup N q hq).1.hasSum)
  change HasSum _ ((scale N)⁻¹ * series (![1,0] : Fin 2 → ZMod N) z)
  rw [expansion, inv_mul_cancel_left₀ (scale_ne_zero N)]
  simpa only [smul_eq_mul, q] using full

theorem normalized_ne_zero (hN : 2 < N) : normalized N ≠ 0 := by
  intro zero
  have e := qExpansion_normalized N 1
  rw [coefficient_one N hN, zero] at e
  simp only [FunLike.coe_zero, Int.cast_one, UpperHalfPlane.qExpansion_zero, map_zero] at e
  exact zero_ne_one e

omit [NeZero N] in
/-- Changing the sign of the marking negates the odd Eisenstein series. -/
theorem opposite (a : Fin 2 → ZMod N) : series (-a) = -series a := by
  have e := slash a (-1)
  have rows : a ᵥ* ((-1 : SL(2,ℤ)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -a := by
    simp [vecMul_neg, vecMul_one]
  rw [rows] at e
  rw [← e]
  ext z
  rw [SL_slash_apply]
  norm_num [denom]

end OggCES.J0.ResidueEisenstein
