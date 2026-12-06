import OggCES.EvenEtaTwistProduct
import OggCES.EvenTwistBranches
import OggCES.AllLevelZeroTwistedSquare

/-! # The function `g^{(r)}` of a twisted function (paper, Lemma opstw(b))

For a prime `r` with `r ∣ M` and a twisted function `g = F v` at level `rM`, the product of
the `r` translates `g(z + j/r)` is a constant times `G(rz)`, where `G` is the twisted
function at level `M` formed by the field norm of `F` and the eta cube with exponents
`rTwist r c`. Its pattern is `U_r` of the pattern of `g`. If `g` is `r`-depleted, `G` is a
square. -/

noncomputable section
namespace OggCES.J0.DyadicCharacter
open Filter Function UpperHalfPlane ModularForm ModularGroup CongruenceFourier CongruenceSubgroup
  CubicCharacter CubicDescent IntegralFourier FourierDivisor PadicDisc OggCES.J0.EtaTwistShift
  OggCES.J0.EtaHalfShift
open scoped Topology MatrixGroups

/-! ### Fractional shifts of generators -/

def shiftGen {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) : TowerGenerator :=
  (((i.divide hr).slash (T^u)).multiply hr)

theorem fractionalShift_generator {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) :
    fractionalShift hr u i.value = (shiftGen hr u i).value := by
  change towerMultiply hr (modularSlash (T^u) (towerDivide hr i.value)) = _
  rw [towerDivide_generator, modularSlash_value, towerMultiply_generator]
  rfl

def shiftPt {r : ℕ} (hr : 0 < r) (u : ℤ) (z : ℍ) : ℍ :=
  dividePoint hr (T^u • dilatePoint r hr z)

theorem coe_shiftPt {r : ℕ} (hr : 0 < r) (u : ℤ) (z : ℍ) :
    (shiftPt hr u z : ℂ) = (z : ℂ) + u/r := by
  change ((T ^ u • dilatePoint r hr z : ℍ) : ℂ) / r = _
  rw [coe_T_zpow_smul_eq]
  change ((r : ℂ) * z + u) / r = _
  field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']

theorem shiftGen_function {r : ℕ} (hr : 0 < r) (u : ℤ) (i : TowerGenerator) :
    (shiftGen hr u i).f = i.f ∘ shiftPt hr u := by
  rw [shiftGen, TowerGenerator.multiply_function]
  funext z
  simp [TowerGenerator.slash_f, Function.comp_apply, SL_slash_apply, shiftPt, TowerGenerator.divide]

/-! ### Exponents -/

/-- Exponents of the eta cube of level `M` produced by the `r` translates. -/
def rTwist (r : ℕ) (c : ℕ → ℤ) (d : ℕ) : ℤ :=
  (if r ∣ d then 0 else ((r:ℤ)+1) * c d) + -(if r ∣ d ∧ ¬ r ∣ d / r then c (d/r) else 0) + r * c (r*d)

theorem twistExponent_three (r : ℕ) (c : ℕ → ℤ) (d : ℕ) :
    twistExponent r (fun d ↦ 3 * c d) d = 3 * rTwist r c d := by
  unfold twistExponent rTwist
  split_ifs <;> ring

theorem sum_twice_divisors {r M : ℕ} (hr : r.Prime) (mp : 0 < M) (rM : r ∣ M) (F : ℕ → ℤ) :
    ∑ d ∈ M.divisors.filter (fun d ↦ r ∣ d ∧ ¬ r ∣ d / r), F d =
      ∑ δ ∈ (r*M).divisors.filter (fun d ↦ ¬ r ∣ d), F (r*δ) := by
  have := congrArg Multiplicative.toAdd
    (prod_twice_divisors (β := Multiplicative ℤ) hr mp rM (fun d ↦ Multiplicative.ofAdd (F d)))
  simpa [toAdd_prod] using this

theorem sum_mul_divisors {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (F : ℕ → ℤ) :
    ∑ d ∈ M.divisors, F (r*d) = ∑ δ ∈ (r*M).divisors.filter (fun d ↦ r ∣ d), F δ := by
  have := congrArg Multiplicative.toAdd
    (prod_mul_divisors (β := Multiplicative ℤ) rp mp (fun d ↦ Multiplicative.ofAdd (F d)))
  simpa [toAdd_prod] using this

theorem sum_rTwist {r g : ℕ} (hr : r.Prime) (gp : 0 < g) (rg : r ∣ g) (c : ℕ → ℤ) :
    ∑ d ∈ g.divisors, rTwist r c d =
      ((r:ℤ)+1) * (∑ δ ∈ (r*g).divisors.filter (fun d ↦ ¬ r ∣ d), c δ) -
        (∑ δ ∈ (r*g).divisors.filter (fun d ↦ ¬ r ∣ d), c δ) +
          r * (∑ δ ∈ (r*g).divisors.filter (fun d ↦ r ∣ d), c δ) := by
  unfold rTwist
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add, add_zero]
  rw [← Finset.mul_sum, filter_coprime_divisors hr gp, sum_twice_divisors hr gp rg,
    sum_mul_divisors hr.pos gp c]
  simp only [Nat.mul_div_cancel_left _ hr.pos]
  ring

theorem rTwist_weight {r M : ℕ} (hr : r.Prime) (mp : 0 < M) (rM : r ∣ M) {c : ℕ → ℤ}
    (w : ∑ d ∈ (r*M).divisors, c d = 0) : ∑ d ∈ M.divisors, rTwist r c d = 0 := by
  rw [sum_rTwist hr mp rM]
  have split := Finset.sum_filter_add_sum_filter_not (r*M).divisors (fun d ↦ r ∣ d) c
  rw [w] at split
  linear_combination (r:ℤ) * split

theorem sum_divisors_mul_coprime {r g : ℕ} (hr : r.Prime) (gp : 0 < g) (rg : ¬ r ∣ g) (c : ℕ → ℤ) :
    ∑ δ ∈ (r*g).divisors, c δ = ∑ d ∈ g.divisors, c d + ∑ d ∈ g.divisors, c (r*d) := by
  rw [← Finset.sum_filter_add_sum_filter_not (r*g).divisors (fun d ↦ r ∣ d), ← sum_mul_divisors hr.pos gp,
    ← filter_coprime_divisors hr gp, add_comm]
  congr 1
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨h, _⟩; exact h
  · intro h
    exact ⟨h, fun hd ↦ rg (hd.trans h.1)⟩

theorem rTwist_pattern {r M : ℕ} (hr : r.Prime) (odd : r ≠ 2) (mp : 0 < M) (rM : r ∣ M) {c : ℕ → ℤ}
    (w : ∑ d ∈ (r*M).divisors, c d = 0) :
    twistPattern M (rTwist r c) = patternU r (twistPattern (r*M) c) := by
  have rp := hr.pos
  have rodd : ((r:ℕ) : ZMod 2) = 1 := binary_odd_cast (hr.odd_of_ne_two odd)
  have rodd' : ((r:ℤ) : ZMod 2) = 1 := by exact_mod_cast rodd
  funext n
  rw [twistPattern_gcd mp _ (rTwist_weight hr mp rM w), patternU,
    twistPattern_gcd (Nat.mul_pos rp mp) c w, twistPattern_gcd (Nat.mul_pos rp mp) c w, rodd, one_mul,
    Nat.mul_comm n r, Nat.gcd_mul_left]
  by_cases dn : r ∣ n
  · rw [if_pos dn]
    have gp : 0 < n.gcd M := Nat.gcd_pos_of_pos_right n mp
    rw [sum_rTwist hr gp (Nat.dvd_gcd dn rM), add_zero,
      ← Finset.sum_filter_add_sum_filter_not (r * n.gcd M).divisors (fun d ↦ r ∣ d)]
    push_cast
    rw [rodd]
    ring_nf
  · rw [if_neg dn]
    have gp : 0 < n.gcd M := Nat.gcd_pos_of_pos_right n mp
    have ng : ¬ r ∣ n.gcd M := fun h ↦ dn (h.trans (Nat.gcd_dvd_left _ _))
    have g1 : n.gcd (r*M) = n.gcd M := by
      rw [Nat.Coprime.gcd_mul_left_cancel_right]
      exact (Nat.Prime.coprime_iff_not_dvd hr).mpr dn
    rw [g1, sum_divisors_mul_coprime hr gp ng]
    have term (d : ℕ) (hd : d ∈ (n.gcd M).divisors) : ((rTwist r c d : ℤ) : ZMod 2) = ((c (r*d) : ℤ) : ZMod 2) := by
      have nd : ¬ r ∣ d := fun h ↦ ng (h.trans (Nat.dvd_of_mem_divisors hd))
      unfold rTwist
      rw [if_neg nd, if_neg (fun h ↦ nd h.1)]
      push_cast
      rw [rodd, show (1:ZMod 2) + 1 = 0 by decide]
      ring
    push_cast
    rw [Finset.sum_congr rfl term]
    ring_nf
    rw [show (2 : ZMod 2) = 0 by decide]
    ring


/-! ### The constant -/

theorem exp_frac_pow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n) ^ n = 1 := by
  rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * ↑Real.pi * Complex.I * (k : ℂ) / n) =
    (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne']]
  exact Complex.exp_nat_mul_two_pi_mul_I k

theorem kappaR_pow {r : ℕ} [NeZero r] (δ : ℕ) : kappaR r δ ^ (24 * r) = 1 := by
  have rp : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have e24 (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / 24) ^ (24 * r) = 1 := by
    rw [pow_mul, ← Complex.exp_nat_mul, show ((24:ℕ):ℂ) * (2 * ↑Real.pi * Complex.I * (k:ℂ) / 24) =
      (k:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I, one_pow]
  have eshift : shiftConstant r ^ (24 * r) = 1 := by
    unfold shiftConstant
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro j _
    have := exp_frac_pow (n := 24 * r) (by positivity) j
    rw [← this]
    congr 2
    push_cast
    field_simp
  unfold kappaR
  split_ifs
  · rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun j _ ↦ e24 _)
  · rw [mul_pow, ← Finset.prod_pow, Finset.prod_eq_one (fun j _ ↦ e24 _), one_mul, eshift]

def twistConstant (r : ℕ) [NeZero r] (N : ℕ) (c : ℕ → ℤ) : ℂ :=
  ∏ δ ∈ N.divisors, kappaR r δ ^ (3 * c δ)

theorem twistConstant_pow {r : ℕ} [NeZero r] (N : ℕ) (c : ℕ → ℤ) : twistConstant r N c ^ (24 * r) = 1 := by
  unfold twistConstant
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro δ _
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, kappaR_pow, one_zpow]

theorem twistConstant_algebraic {r : ℕ} [NeZero r] (N : ℕ) (c : ℕ → ℤ) :
    twistConstant r N c ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by have := NeZero.ne r; positivity : 0 < 24 * r)
    (by rw [twistConstant_pow]; exact isAlgebraic_one))

def twistConst (r : ℕ) [NeZero r] (N : ℕ) (c : ℕ → ℤ) : algebraicClosure ℚ ℂ :=
  ⟨twistConstant r N c, twistConstant_algebraic N c⟩

theorem twistConstant_ne {r : ℕ} [NeZero r] (N : ℕ) (c : ℕ → ℤ) : twistConstant r N c ≠ 0 := by
  intro h
  have := twistConstant_pow (r := r) N c
  rw [h, zero_pow (by have := NeZero.ne r; positivity)] at this
  exact zero_ne_one this

/-! ### The tower identity -/

theorem germ_prod {α ι : Type*} {l : Filter α} (s : Finset ι) (F : ι → α → ℂ) :
    ∏ i ∈ s, ((F i : α → ℂ) : Germ l ℂ) = ((fun x ↦ ∏ i ∈ s, F i x : α → ℂ) : Germ l ℂ) := by
  rw [show ((fun x ↦ ∏ i ∈ s, F i x : α → ℂ)) = ∏ i ∈ s, F i by funext x; simp [Finset.prod_apply]]
  exact (map_prod (Germ.coeRingHom l) F s).symm

theorem twistProduct_etaTwistGenerator {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (rM : r ∣ M) (c : ℕ → ℤ)
    (w : ∑ d ∈ (r*M).divisors, c d = 0) :
    twistProduct (Fact.out : r.Prime).pos 1 (etaTwistGenerator (Nat.mul_pos (Fact.out : r.Prime).pos mp) c w).value =
      (constantGenerator (twistConst r (r*M) c)).value *
        towerMultiply (Fact.out : r.Prime).pos
          (etaTwistGenerator mp (rTwist r c) (rTwist_weight Fact.out mp rM w)).value := by
  have hr : r.Prime := Fact.out
  have rp := hr.pos
  let z : ℍ := ⟨Complex.I, by simp⟩
  apply (interiorGerm z).injective
  unfold twistProduct
  simp_rw [fractionalShift_generator]
  rw [map_prod, map_mul, towerMultiply_generator, interiorGerm_generator, interiorGerm_generator]
  simp_rw [interiorGerm_generator]
  apply Subtype.ext
  change (DiscCenter.germs (z:ℂ)).subtype (∏ j, _) = (DiscCenter.germs (z:ℂ)).subtype (_ * _)
  rw [map_prod, map_mul]
  change ∏ j : ZMod r, (((shiftGen rp ((1:ℤ) * (j.val:ℤ))
      (etaTwistGenerator (Nat.mul_pos rp mp) c w)).f ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) =
    (((constantGenerator (twistConst r (r*M) c)).f ∘ ofComplex : ℂ → ℂ) : Germ (𝓝[≠] (z:ℂ)) ℂ) *
      ((((etaTwistGenerator mp (rTwist r c) (rTwist_weight hr mp rM w)).multiply rp).f ∘ ofComplex : ℂ → ℂ) :
        Germ (𝓝[≠] (z:ℂ)) ℂ)
  rw [germ_prod, ← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro q
  simp only [comp_apply, shiftGen_function, TowerGenerator.multiply_function]
  change ∏ j : ZMod r, etaTwist (r*M) c (shiftPt rp ((1:ℤ) * (j.val:ℤ)) (ofComplex q)) =
    twistConstant r (r*M) c * etaTwist M (rTwist r c) (dilatePoint r rp (ofComplex q))
  have hu := (ofComplex q).im_pos
  have key := etaProduct_twist mp rM (fun d ↦ 3 * c d) hu
  simp only [twistExponent_three] at key
  unfold etaTwist etaProduct
  simp only [coe_shiftPt]
  rw [show (dilatePoint r rp (ofComplex q) : ℂ) = r * (ofComplex q : ℂ) from rfl]
  convert key using 3
  all_goals first | rfl | (push_cast; ring_nf)


theorem twistProduct_mul {r : ℕ} [NeZero r] (hr : 0 < r) (s : ℤ) (a b : tower) :
    twistProduct hr s (a * b) = twistProduct hr s a * twistProduct hr s b := by
  unfold twistProduct
  simp only [map_mul, Finset.prod_mul_distrib]

/-- Paper, Lemma opstw(b), in the tower: `g^{(r)}(z) = C · G(rz)`. -/
theorem twistProduct_etaTwistedFunction {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (rM : r ∣ M)
    (f : Functions (r*M)) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0) :
    twistProduct (Fact.out : r.Prime).pos 1 (etaTwistedFunction (Nat.mul_pos (Fact.out : r.Prime).pos mp) f c w) =
      (constantGenerator (twistConst r (r*M) c)).value *
        towerMultiply (Fact.out : r.Prime).pos (etaTwistedFunction mp (ParabolicNorm.fieldNorm mp Fact.out f)
          (rTwist r c) (rTwist_weight Fact.out mp rM w)) := by
  have hr : r.Prime := Fact.out
  rw [etaTwistedFunction, twistProduct_mul, twistProduct_etaTwistGenerator mp rM c w, etaTwistedFunction,
    map_mul, ← normTwist_product mp rM f]
  have deg : fieldEmbedding (r*M) (normTwist mp hr f).toMul.val =
      towerMultiply hr.pos (fieldEmbedding M (ParabolicNorm.fieldNorm mp hr f).toMul.val) :=
    (multiply_degeneracy hr.pos (dvd_refl (r*M)) _).symm
  rw [deg]
  ring

/-- If `g` is `r`-depleted, `g^{(r)}` is a constant times the square of `y(rz)`. -/
theorem depleted_twistProduct_square {r M : ℕ} [Fact r.Prime] (odd : r ≠ 2) (mp : 0 < M) (rM : r ∣ M)
    (f : Functions (r*M)) (inside : InteriorMultiple 2 f) (c : ℕ → ℤ) (w : ∑ d ∈ (r*M).divisors, c d = 0)
    (dep : ∀ n > 0, patternU r (rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c) n = 0) :
    ∃ y : tower,
      twistProduct (Fact.out : r.Prime).pos 1 (etaTwistedFunction (Nat.mul_pos (Fact.out : r.Prime).pos mp) f c w) =
        (constantGenerator (twistConst r (r*M) c)).value * (towerMultiply (Fact.out : r.Prime).pos y)^2 := by
  have hr : r.Prime := Fact.out
  have zero : rationalFourierPattern 2 M (ParabolicNorm.fieldNorm mp hr f) + twistPattern M (rTwist r c) = 0 := by
    rw [CubicDescent.fieldNorm_pattern (r := r) mp 2 rM f, rTwist_pattern hr odd mp rM w, ← binary_patternU_add]
    funext n
    rcases n.eq_zero_or_pos with rfl | hn
    · have h0 : (rationalFourierPattern 2 (r*M) f + twistPattern (r*M) c) 0 = 0 := rfl
      simp only [patternU, Nat.zero_mul, h0, dvd_zero, if_true, mul_zero, add_zero, Pi.zero_apply]
    · exact dep n hn
  obtain ⟨y, hy⟩ := etaTwisted_square_of_zero_pattern mp _ (even_interior_fieldNorm mp rM f inside) _
    (rTwist_weight hr mp rM w) zero
  refine ⟨y, ?_⟩
  rw [twistProduct_etaTwistedFunction mp rM f c w, ← hy, map_pow]

end OggCES.J0.DyadicCharacter
