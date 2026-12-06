import OggCES.TowerMultiplyCoordinate
import OggCES.SupportedRationalDescent
import OggCES.ZeroPatternRationalDescent

section
noncomputable section
namespace OggCES.J0.PadicDisc

open CongruenceFourier TraceCongruence IntegralFourier

/-- In the original coordinate, the supported branch is a rational scalar,
the pull of a nonzero function of lower level, and an actual rational ℓ-th power. -/
theorem rational_factor_of_supported_pattern_of_criteria {M ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hm : 0 < M) (hr : r.Prime) (large : 5 ≤ ℓ) (a : jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr.pos hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) m = 0) :
    ∃ v : jField M, ∃ b : jField (r*M), ∃ c : ℚ, c ≠ 0 ∧ v.val ≠ 0 ∧ b.val ≠ 0 ∧
      a.val = algebraMap ℚ K c * (degeneracy hr.ne_zero (dvd_refl (r*M)) v).val * b.val^ℓ := by
  obtain ⟨v,y,eq⟩ := lower_rational_factor_of_supported_of_criteria crit hm hr large a nz divisor supported
  let N := r*M
  let old := degeneracy hr.ne_zero (dvd_refl N) v
  let F := a / old
  let z := towerMultiply hr.pos y
  have power : (rationalFixedEmbedding N F).val = z^ℓ := pull_root_of_divided_factor hr.pos nz eq
  have hp : ℓ.Prime := Fact.out
  have nN : 0<N := Nat.mul_pos hr.pos hm
  have ne : towerDivide hr.pos (rationalFixedEmbedding N a).val ≠ 0 := by
    apply (map_ne_zero _).mpr
    intro h
    have h' : rationalFixedEmbedding N a = 0 := Subtype.ext h
    exact nz (congrArg Subtype.val ((map_eq_zero _).mp h'))
  have vn : v ≠ 0 := by
    intro h
    apply ne
    simpa [h] using eq
  have yn : y ≠ 0 := by
    intro h
    apply ne
    simpa [h,zero_pow hp.ne_zero] using eq
  have zn : z ≠ 0 := (map_ne_zero _).mpr yn
  have fix := rational_power_modular_root nN hp large z F power.symm
  obtain ⟨b,c,hc,fac⟩ := rational_radical_up_to_scalar nN hp.pos z zn fix F power
  have on : old.val ≠ 0 := fun h ↦ vn ((map_eq_zero _).mp (Subtype.ext h : old = 0))
  have eqn : a.val = algebraMap ℚ K c * old.val * b.val^ℓ := by
    change a.val / old.val = _ at fac
    exact ((div_eq_iff on).mp fac).trans (by ring)
  have bn : b.val ≠ 0 := by
    intro h
    exact nz (by simpa [h,zero_pow hp.ne_zero] using eqn)
  exact ⟨v,b,c,hc,(fun z ↦ vn (Subtype.ext z)),bn,eqn⟩

theorem rational_factor_of_supported_pattern (cdt : IntegerCDT) {M ℓ r : ℕ} [Fact ℓ.Prime]
    (hm : 0 < M) (hr : r.Prime) (large : 5 ≤ ℓ) (a : jField (r*M)) (nz : a.val ≠ 0)
    (divisor : FourierDivisor.OrdersDivisible (Nat.mul_pos hr.pos hm).ne' a ℓ)
    (supported : ∀ m > 0, ¬r ∣ m → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a nz)) m = 0) :
    ∃ v : jField M, ∃ b : jField (r*M), ∃ c : ℚ, c ≠ 0 ∧ v.val ≠ 0 ∧ b.val ≠ 0 ∧
      a.val = algebraMap ℚ K c * (degeneracy hr.ne_zero (dvd_refl (r*M)) v).val * b.val^ℓ :=
  rational_factor_of_supported_pattern_of_criteria (.ofIntegerCDT ℓ cdt) hm hr large a nz divisor supported

/-- Unit factorization retaining the rational scalar as a unit of ℚ. -/
theorem units_factor_with_rational_scalar_of_criteria {N ℓ r : ℕ} [Fact ℓ.Prime] (crit : OggCES.J0.PadicDisc.RootFourierCriteria ℓ)
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : LargePrime.Allowed (FourierDivisor.openDivisor hn.ne') ℓ u)
    (supported : ∀ i > 0, ¬r ∣ i → Weierstrass.pattern ℓ
      (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) i = 0) :
    ∃ v : Functions (N/r), ∃ c : ℚˣ, ∃ b : Functions N,
      u = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) + pull N r v + ℓ • b := by
  have nz : u.toMul.val.val ≠ 0 := fun h ↦ u.toMul.ne_zero (Subtype.ext h)
  have aux {M L : ℕ} (h : L=r*M) (hm : 0<M) (hn : 0<L) (a : jField L) (na : a.val≠0)
      (dv : FourierDivisor.OrdersDivisible hn.ne' a ℓ)
      (sp : ∀ i > 0, ¬r ∣ i → Weierstrass.pattern ℓ (Additive.ofMul (fourierUnit ℓ a na)) i = 0) :
      ∃ v : jField M, ∃ b : jField L, ∃ c : ℚ, c ≠ 0 ∧ v.val ≠ 0 ∧ b.val ≠ 0 ∧
        a.val = algebraMap ℚ K c * substitute r hr.ne_zero v.val * b.val^ℓ := by
    subst L
    exact rational_factor_of_supported_pattern_of_criteria crit hm hr large a na dv sp
  obtain ⟨v,b,c,nc,nv,nb,fac⟩ := aux (Nat.mul_div_cancel' dr).symm
    (Nat.div_pos (Nat.le_of_dvd hn dr) hr.pos) hn u.toMul.val nz
    ((FourierDivisor.openDivisor_multiple_iff hn.ne' u ℓ).mp divisor) supported
  let V : Functions (N/r) := Additive.ofMul (Units.mk0 v (fun h ↦ nv (congrArg Subtype.val h)))
  let B : Functions N := Additive.ofMul (Units.mk0 b (fun h ↦ nb (congrArg Subtype.val h)))
  let C := Units.mk0 c nc
  refine ⟨V,C,B,?_⟩
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  have pv := congrArg Units.val (fourier_pull hr.ne_zero dr V)
  change (pull N r V).toMul.val.val = substitute r hr.ne_zero v.val at pv
  change u.toMul.val.val = algebraMap ℚ K c * (pull N r V).toMul.val.val * b.val ^ ℓ
  rwa [pv]

theorem units_factor_with_rational_scalar (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : LargePrime.Allowed (FourierDivisor.openDivisor hn.ne') ℓ u)
    (supported : ∀ i > 0, ¬r ∣ i → Weierstrass.pattern ℓ
      (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) i = 0) :
    ∃ v : Functions (N/r), ∃ c : ℚˣ, ∃ b : Functions N,
      u = Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c) + pull N r v + ℓ • b :=
  units_factor_with_rational_scalar_of_criteria (.ofIntegerCDT ℓ cdt) hn hr dr large u divisor supported

/-- The same result in the actual additive unit groups used for divisors.
The residual unit is a rational constant and consequently has zero divisor. -/
theorem units_factor_of_supported_pattern (cdt : IntegerCDT) {N ℓ r : ℕ} [Fact ℓ.Prime]
    (hn : 0 < N) (hr : r.Prime) (dr : r ∣ N) (large : 5 ≤ ℓ) (u : Functions N)
    (divisor : LargePrime.Allowed (FourierDivisor.openDivisor hn.ne') ℓ u)
    (supported : ∀ i > 0, ¬r ∣ i → Weierstrass.pattern ℓ
      (Additive.ofMul (fourierUnit ℓ u.toMul.val (fun h ↦ u.toMul.ne_zero (Subtype.ext h)))) i = 0) :
    ∃ v : Functions (N/r), ∃ c b : Functions N,
      FourierDivisor.openDivisor hn.ne' c = 0 ∧ u = c + pull N r v + ℓ • b := by
  obtain ⟨v,c,b,e⟩ := units_factor_with_rational_scalar cdt hn hr dr large u divisor supported
  exact ⟨v,_,b,rational_constant_open_divisor hn c,e⟩

/-- A rational scalar contributes no Euler exponents to the p-adic pattern. -/
theorem rational_constant_pattern (p N : ℕ) [Fact p.Prime] (c : ℚˣ) :
    ((Weierstrass.pattern p).comp ((padic p).comp (fourier N)))
      (Additive.ofMul (Units.map (algebraMap ℚ (jField N)).toMonoidHom c)) = 0 := by
  apply LargePrime.constantRatioPattern
  let q : ℚ := c.val
  have num : q.num ≠ 0 := Rat.num_ne_zero.mpr c.ne_zero
  have den := q.den_nz
  refine ⟨(q.num : ℤ_[p]),(q.den : ℤ_[p]),Int.cast_ne_zero.mpr num,Nat.cast_ne_zero.mpr den,?_⟩
  apply Units.ext
  change specialize ℤ_[p] ((algebraMap ℚ (jField N) q).val) =
    algebraMap (PowerSeries ℤ_[p]) _ (PowerSeries.C (q.num : ℤ_[p])) /
    algebraMap (PowerSeries ℤ_[p]) _ (PowerSeries.C (q.den : ℤ_[p]))
  change specialize ℤ_[p] (q : K) = _
  rw [map_ratCast, Rat.cast_def]
  congr 1 <;> simp

end OggCES.J0.PadicDisc
