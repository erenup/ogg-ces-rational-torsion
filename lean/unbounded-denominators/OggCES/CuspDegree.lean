module

public import OggCES.CuspOrderMatrix
public import Mathlib.Data.Nat.Factorization.Induction

/-! # The common degree of the columns of the eta cusp order matrix

Each denominator c has φ(gcd(c,N/c)) cusps. With these multiplicities all
dilated discriminants have degree ψ(N), Dedekind's psi function.
-/

@[expose] public section

noncomputable section

namespace OggCES.J0

open scoped BigOperators

/-- Number of cusps with a specified denominator in Γ₀(N). -/
def cuspMultiplicity (N c : ℕ) := (c.gcd (N/c)).totient

/-- Dedekind's psi function, given as the product of p^e+p^(e-1) over
the exact prime powers dividing the level. -/
def dedekindPsi (N : ℕ) := N.factorization.prod (fun p e ↦ p^e+p^(e-1))

private theorem psi_coprime {A B : ℕ} (cop : A.Coprime B) :
    dedekindPsi (A*B) = dedekindPsi A * dedekindPsi B := by
  unfold dedekindPsi
  rw [Nat.factorization_mul_of_coprime cop, Finsupp.prod_add_index_of_disjoint]
  exact cop.disjoint_primeFactors

private theorem psi_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    dedekindPsi (p^(e+1)) = p^(e+1)+p^e := by
  change (∏ q ∈ (p^(e+1)).primeFactors, (q^((p^(e+1)).factorization q) +
    q^((p^(e+1)).factorization q-1))) = _
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.prod_singleton, Nat.factorization_pow_self hp]
  simp

private theorem psi_pos (N : ℕ) : 0 < dedekindPsi N := by
  change 0 < ∏ p ∈ N.primeFactors, (p^(N.factorization p) + p^(N.factorization p-1))
  apply Finset.prod_pos
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors (n := N) hp
  exact Nat.add_pos_left (pow_pos hp'.pos _) _

private def columnTerm (N c d : ℕ) : ℕ :=
  cuspMultiplicity N c * (N / N.gcd (c^2)) * (c.gcd d)^2

private def columnNumerator (N d : ℕ) : ℕ := ∑ c ∈ N.divisors, columnTerm N c d

private theorem split_gcd {a b x y : ℕ} (hbx : b.Coprime x) (hay : a.Coprime y)
    (hxy : x.Coprime y) : (a*b).gcd (x*y) = a.gcd x * b.gcd y := by
  rw [hxy.gcd_mul, hbx.gcd_mul_right_cancel, hay.gcd_mul_left_cancel]

private theorem term_coprime {A B c e d f : ℕ} (cop : A.Coprime B)
    (hc : c ∣ A) (he : e ∣ B) (hd : d ∣ A) (hf : f ∣ B) :
    columnTerm (A*B) (c*e) (d*f) = columnTerm A c d * columnTerm B e f := by
  have cross {s t : ℕ} (hs : s ∣ A) (ht : t ∣ B) : s.Coprime t :=
    (cop.of_dvd_left hs).of_dvd_right ht
  have hA := Nat.div_dvd_of_dvd hc
  have hB := Nat.div_dvd_of_dvd he
  have mult : cuspMultiplicity (A*B) (c*e) = cuspMultiplicity A c * cuspMultiplicity B e := by
    unfold cuspMultiplicity
    rw [Nat.mul_div_mul_comm hc he, split_gcd (cross hA he).symm (cross hc hB) (cross hA hB)]
    exact Nat.totient_mul (cross ((Nat.gcd_dvd_left ..).trans hc) ((Nat.gcd_dvd_left ..).trans he))
  have width : (A*B)/(A*B).gcd ((c*e)^2) = A/A.gcd (c^2) * (B/B.gcd (e^2)) := by
    rw [mul_pow, split_gcd ((cross hc (dvd_refl B)).symm.pow_right 2)
      ((cross (dvd_refl A) he).pow_right 2) (((cross hc he).pow_left 2).pow_right 2),
      Nat.mul_div_mul_comm (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)]
  unfold columnTerm
  rw [mult, width, split_gcd (cross hd he).symm (cross hc hf) (cross hd hf), mul_pow]
  ring

/-- Coprime levels identify pairs of divisors with divisors of the product. -/
private def divisorPair {A B : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (cop : A.Coprime B) :
    LevelDivisors A × LevelDivisors B ≃ LevelDivisors (A*B) where
  toFun u := ⟨u.1.val*u.2.val, Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp u.1.property).1
      (Nat.mem_divisors.mp u.2.property).1, mul_ne_zero ha hb⟩⟩
  invFun d := (⟨d.val.gcd A, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., ha⟩⟩,
    ⟨d.val.gcd B, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hb⟩⟩)
  left_inv := by
    rintro ⟨c,e⟩
    have hc := (Nat.mem_divisors.mp c.property).1
    have he := (Nat.mem_divisors.mp e.property).1
    apply Prod.ext <;> apply Subtype.ext
    · exact ((cop.of_dvd_right he).symm.gcd_mul_right_cancel c.val).trans (Nat.gcd_eq_left hc)
    · exact ((cop.of_dvd_left hc).gcd_mul_left_cancel e.val).trans (Nat.gcd_eq_left he)
  right_inv d := by
    apply Subtype.ext
    exact (cop.gcd_mul d.val).symm.trans (Nat.gcd_eq_left (Nat.mem_divisors.mp d.property).1)

private theorem column_coprime {A B d f : ℕ} (ha : A ≠ 0) (hb : B ≠ 0) (cop : A.Coprime B)
    (hd : d ∣ A) (hf : f ∣ B) :
    columnNumerator (A*B) (d*f) = columnNumerator A d * columnNumerator B f := by
  let E := divisorPair ha hb cop
  unfold columnNumerator
  rw [← Finset.sum_coe_sort (A*B).divisors (fun c ↦ columnTerm (A*B) c (d*f)),
    ← Finset.sum_coe_sort A.divisors (fun c ↦ columnTerm A c d),
    ← Finset.sum_coe_sort B.divisors (fun c ↦ columnTerm B c f)]
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦
    term_coprime cop (Nat.mem_divisors.mp c.property).1 (Nat.mem_divisors.mp e.property).1 hd hf

private theorem cusp_gcd_powers (p a b : ℕ) : (p^a).gcd (p^b) = p^(min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private theorem cusp_geom_sum (p : ℕ) (hp : 0 < p) (b a : ℕ) :
    (∑ t ∈ Finset.range a, (p-1) * p^(b+t)) + p^b = p^(b+a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, ← Nat.add_assoc, pow_succ]
    have h : p-1+1 = p := by omega
    rw [← one_add_mul, Nat.add_comm 1, h, mul_comm]

private theorem cusp_geom_rev_sum (p : ℕ) (hp : 0 < p) (b a : ℕ) :
    (∑ t ∈ Finset.range a, (p-1) * p^(b+(a-1-t))) + p^b = p^(b+a) := by
  rw [Finset.sum_range_reflect (fun t => (p-1) * p^(b+t)) a]
  exact cusp_geom_sum p hp b a

private def cuspPrimeTerm (p e j i : ℕ) : ℕ :=
  ((p^i).gcd (p^e/p^i)).totient * (p^e / (p^e).gcd ((p^i)^2)) * ((p^i).gcd (p^j))^2

private theorem cuspPrimeTerm_start (p : ℕ) (e j : ℕ) :
    cuspPrimeTerm p e j 0 = p^e := by simp [cuspPrimeTerm]

private theorem cuspPrimeTerm_end {p : ℕ} (hp : p.Prime) {e j : ℕ} (hj : j ≤ e) :
    cuspPrimeTerm p e j e = p^(2*j) := by
  rw [cuspPrimeTerm, Nat.pow_div (le_refl e) hp.pos, Nat.sub_self, pow_zero]
  rw [← pow_mul, cusp_gcd_powers, min_eq_left (by omega : e ≤ e*2), Nat.div_self (pow_pos hp.pos e),
    cusp_gcd_powers, min_eq_right hj, ← pow_mul]
  simp [Nat.mul_comm]

private theorem cuspPrimeTerm_mid {p : ℕ} (hp : p.Prime) {k i : ℕ}
    (hi : i < k) (j : ℕ) :
    cuspPrimeTerm p (k+1) j (i+1) = (p-1) * p^(k-(i+1)+2*min (i+1) j) := by
  rw [cuspPrimeTerm, Nat.pow_div (by omega : i+1 ≤ k+1) hp.pos, cusp_gcd_powers,
    Nat.totient_prime_pow hp (by omega), ← pow_mul, cusp_gcd_powers,
    Nat.pow_div (min_le_left ..) hp.pos, cusp_gcd_powers, ← pow_mul]
  rw [mul_comm _ (p-1), mul_assoc, ← pow_add, mul_assoc, ← pow_add]
  congr 2
  omega

/-- Weighted degree of a prime-power column, with denominators cleared. -/
theorem cuspWeightedSum_prime_pow {p : ℕ} (hp : p.Prime) (k j : ℕ) (hj : j ≤ k+1) :
    ∑ c ∈ (p^(k+1)).divisors, (c.gcd (p^(k+1)/c)).totient *
      (p^(k+1)/(p^(k+1)).gcd (c^2)) * (c.gcd (p^j))^2 =
    p^j * (p^(k+1)+p^k) := by
  rw [Nat.sum_divisors_prime_pow hp]
  change (∑ i ∈ Finset.range (k+1+1), cuspPrimeTerm p (k+1) j i) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ', cuspPrimeTerm_start p, cuspPrimeTerm_end hp hj]
  let a := min j k
  have ha : a ≤ k := min_le_right _ _
  have haj : a ≤ j := min_le_left _ _
  have hsum : (∑ i ∈ Finset.range k, cuspPrimeTerm p (k+1) j (i+1)) =
      (∑ t ∈ Finset.range a, (p-1) * p^(k+1+t)) +
      ∑ t ∈ Finset.range (k-a), (p-1) * p^(2*j+(k-a-1-t)) := by
    conv_lhs =>
      rw [show k = a+(k-a) by omega, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [show a + (k-a) = k by omega, cuspPrimeTerm_mid hp (by omega), min_eq_left (by omega)]
      congr 2
      omega
    · apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hej : j ≤ a+t+1 := by dsimp [a] at *; omega
      rw [show a + (k-a) = k by omega, cuspPrimeTerm_mid hp (by omega), min_eq_right hej]
      congr 2
      omega
  rw [hsum, Nat.add_right_comm _ _ (p^(k+1)), cusp_geom_sum p hp.pos,
    Nat.add_assoc, cusp_geom_rev_sum p hp.pos]
  by_cases h : j ≤ k
  · simp only [a, min_eq_left h]
    rw [show 2*j+(k-j) = j+k by omega, show k+1+j = j+(k+1) by omega, pow_add p j, pow_add p j]
    ring
  · have he : j = k+1 := by omega
    subst j
    simp only [a, min_eq_right (Nat.le_succ k), Nat.sub_self, Nat.add_zero]
    rw [show 2*(k+1) = (k+1)+(k+1) by omega, pow_add p (k+1), pow_add p (k+1)]
    ring

private theorem columnNumerator_eq (N : ℕ) :
    ∀ d, 0 < N → d ∣ N → columnNumerator N d = d*dedekindPsi N := by
  induction N using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    intro d hN hd
    cases e with
    | zero =>
      rw [pow_zero] at hd ⊢
      obtain rfl := Nat.eq_one_of_dvd_one hd
      simp [columnNumerator, columnTerm, cuspMultiplicity, dedekindPsi]
    | succ k =>
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      rw [psi_prime_pow hp]
      exact cuspWeightedSum_prime_pow hp k j hj
  | coprime A B hA hB cop ihA ihB =>
    intro d _ hd
    have hdA := Nat.gcd_dvd_right d A
    have hdB := Nat.gcd_dvd_right d B
    have hprod : d.gcd A * d.gcd B = d := (cop.gcd_mul d).symm.trans (Nat.gcd_eq_left hd)
    calc
      columnNumerator (A*B) d = columnNumerator (A*B) (d.gcd A*d.gcd B) := by rw [hprod]
      _ = (d.gcd A*dedekindPsi A) * (d.gcd B*dedekindPsi B) := by
        rw [column_coprime (by omega) (by omega) cop hdA hdB, ihA _ (by omega) hdA, ihB _ (by omega) hdB]
      _ = (d.gcd A*d.gcd B)*(dedekindPsi A*dedekindPsi B) := by ring
      _ = d*dedekindPsi (A*B) := by rw [hprod, psi_coprime cop]

/-- The degree of every dilated discriminant, counted with the Γ₀(N) cusp
multiplicities, is the same explicit positive integer ψ(N). -/
theorem integralCuspOrders_degree (N : ℕ) (hN : 0 < N) (d : LevelDivisors N) :
    ∑ c : LevelDivisors N, (cuspMultiplicity N c.val : ℤ) * integralCuspOrders N c d =
      (dedekindPsi N : ℤ) := by
  have hd : d.val ≠ 0 := (Nat.pos_of_mem_divisors d.property).ne'
  have entry (c : LevelDivisors N) : integralCuspOrders N c d * (d.val : ℤ) =
      ((N / N.gcd (c.val^2) : ℕ) : ℤ) * (c.val.gcd d.val : ℤ)^2 := by
    have he := (etaCuspOrderMatrix_entry N c d).symm
    change (integralCuspOrders N c d : ℚ) =
      ((N / N.gcd (c.val^2) : ℕ) : ℚ) * (c.val.gcd d.val : ℚ)^2 / d.val at he
    apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hd)).mp he
  apply mul_right_cancel₀ (show (d.val : ℤ) ≠ 0 by exact_mod_cast hd)
  rw [Finset.sum_mul]
  calc
    _ = ∑ c : LevelDivisors N, (columnTerm N c.val d.val : ℤ) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_assoc, entry]
      simp [columnTerm, mul_assoc]
    _ = (columnNumerator N d.val : ℤ) := by
      rw [columnNumerator, Nat.cast_sum]
      exact Finset.sum_coe_sort N.divisors (fun c ↦ (columnTerm N c d.val : ℤ))
    _ = _ := by rw [columnNumerator_eq N _ hN (Nat.mem_divisors.mp d.property).1, Nat.cast_mul, mul_comm]

/-- The standard arithmetic cusp multiplicities give an unconditional
finite-index realization by weight-zero eta quotients at every denominator. -/
theorem exists_etaProduct_of_cusp_orders (N : ℕ) (hN : 0 < N) :
    ∃ m : ℤ, 0 < m ∧ ∀ y : LevelDivisors N → ℤ,
      (∑ c : LevelDivisors N, (cuspMultiplicity N c.val : ℤ)*y c) = 0 →
      ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ ∀ c : LevelDivisors N,
        let g := denominatorCusp c.val
        let W := gammaZeroCuspWidth N g
        let F := UpperHalfPlane.cuspFunction W
          (fun z : UpperHalfPlane ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = (m*y c : ℤ) :=
  exists_etaProduct_of_degree_zero_orders N hN _ _
    (Nat.cast_ne_zero.mpr (psi_pos N).ne') (integralCuspOrders_degree N hN)

open scoped MatrixGroups

/-- Denominator of the Γ₀(N) cusp γ∞, viewed as a divisor of the level. -/
def cuspLevelDivisor (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) : LevelDivisors N :=
  ⟨N.gcd (g 1 0).natAbs, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hN.ne'⟩⟩

/-- The order in the actual least period is identical for all cusps of
the same denominator. This includes the cusp at infinity. -/
theorem etaCuspOrder_eq_denominator (N : ℕ) (hN : 0 < N) (g : SL(2,ℤ)) (a : ℕ → ℤ) :
    let g' := denominatorCusp (cuspLevelDivisor N hN g).val
    etaCuspOrder (gammaZeroCuspWidth N g) N a g =
      etaCuspOrder (gammaZeroCuspWidth N g') N a g' := by
  let u := (g 1 0).natAbs
  let t := N.gcd u
  have hr : ((denominatorCusp t) 1 0).natAbs = t := Int.natAbs_natCast _
  have hg : N.gcd (u^2) = N.gcd (t^2) := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) gcd_pow_right_dvd_pow_gcd)
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans
      (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right N u) 2)))
  apply Finset.sum_congr rfl
  intro d hd
  have ht : d.gcd t = d.gcd u := by
    dsimp only [t]
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.mem_divisors.mp hd).1]
  have hp := Nat.pos_of_mem_divisors hd
  change (dilatedCuspOrder (gammaZeroCuspWidth N g) d g : ℤ) * _ =
    (dilatedCuspOrder (gammaZeroCuspWidth N (denominatorCusp t)) d (denominatorCusp t) : ℤ) * _
  simp only [dilatedCuspOrder_eq_gcd _ _ hp, gammaZeroCuspWidth, hr]
  change (↑(N / N.gcd (u^2) * (d.gcd u)^2 / d) : ℤ) * _ =
    (↑(N / N.gcd (t^2) * (d.gcd t)^2 / d) : ℤ) * _
  rw [hg, ht]

/-- Unconditional eta realization in the least-width coordinate of every
cusp γ∞. The multiplier depends only on the positive level. -/
theorem exists_etaProduct_at_all_cusps (N : ℕ) (hN : 0 < N) :
    ∃ m : ℤ, 0 < m ∧ ∀ y : LevelDivisors N → ℤ,
      (∑ c : LevelDivisors N, (cuspMultiplicity N c.val : ℤ)*y c) = 0 →
      ∃ a : ℕ → ℤ, (∑ d ∈ N.divisors, a d) = 0 ∧ ∀ g : SL(2,ℤ),
        let W := gammaZeroCuspWidth N g
        let F := UpperHalfPlane.cuspFunction W
          (fun z : UpperHalfPlane ↦ etaProduct N (fun d ↦ 24*a d) (g • z))
        MeromorphicAt F 0 ∧ meromorphicOrderAt F 0 = (m*y (cuspLevelDivisor N hN g) : ℤ) := by
  obtain ⟨m, hm, all⟩ := exists_etaProduct_of_cusp_orders N hN
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  obtain ⟨a, weight, ha⟩ := all y hy
  refine ⟨a, weight, fun g ↦ ?_⟩
  let c := cuspLevelDivisor N hN g
  have h := etaProduct_order_at_gammaZero_cusp N hN g a weight
  have hr := etaProduct_order_at_gammaZero_cusp N hN (denominatorCusp c.val) a weight
  refine ⟨h.1, h.2.trans ?_⟩
  rw [etaCuspOrder_eq_denominator N hN g a]
  exact hr.2.symm.trans (ha c).2

end OggCES.J0
