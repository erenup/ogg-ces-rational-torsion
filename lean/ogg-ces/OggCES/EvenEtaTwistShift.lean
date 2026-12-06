import OggCES.EvenEtaHalfShift
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! # The translates of the Dedekind eta function by `j/r`

For a prime `r`, `∏_{j<r} η(z + j/r) · η(r²z) = C_r · η(rz)^{r+1}` with an explicit root of
unity `C_r`. Writing `φ(q) = ∏ (1 - qⁿ⁺¹)`, this is `∏_j φ(ζʲ q) · φ(q^{r²}) = φ(q^r)^{r+1}`,
obtained by splitting off the multiples of `r` and using `∏_j (1 - ζ^{jm} x) = 1 - x^r`
for `r ∤ m`. (Paper, Lemma formal, at the eta function.) -/

noncomputable section
namespace OggCES.J0.EtaTwistShift
open Function Periodic ModularForm OggCES.J0.EtaHalfShift Polynomial

/-- `∏_{j<r} (1 - ηʲ y) = 1 - y^r` for a primitive `r`-th root of unity `η`. -/
theorem prod_one_sub_root {r : ℕ} (hr : 0 < r) {μ : ℂ} (h : IsPrimitiveRoot μ r) (y : ℂ) :
    ∏ j ∈ Finset.range r, (1 - μ^j * y) = 1 - y^r := by
  classical
  have img : (Finset.range r).image (fun j ↦ μ^j) = nthRootsFinset r (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_nthRootsFinset hr, ← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn (fun a ha b hb e ↦ h.pow_inj
        (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) e), Finset.card_range]
  have poly : ∀ x : ℂ, x^r - 1 = ∏ j ∈ Finset.range r, (x - μ^j) := by
    intro x
    have e := congrArg (Polynomial.eval x) (X_pow_sub_one_eq_prod hr h)
    rw [← img, Finset.prod_image (fun a ha b hb e ↦ h.pow_inj (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb) e)] at e
    simpa [Polynomial.eval_prod] using e
  by_cases hy : y = 0
  · subst hy; simp [zero_pow hr.ne']
  · calc ∏ j ∈ Finset.range r, (1 - μ^j * y) = ∏ j ∈ Finset.range r, (y * (y⁻¹ - μ^j)) :=
          Finset.prod_congr rfl (fun j _ ↦ by rw [mul_sub, mul_inv_cancel₀ hy]; ring)
      _ = y^r * ∏ j ∈ Finset.range r, (y⁻¹ - μ^j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ = y^r * (y⁻¹^r - 1) := by rw [poly]
      _ = 1 - y^r := by rw [inv_pow, mul_sub, mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]


private theorem summable_sub_pow {w : ℂ} (hw : ‖w‖ < 1) : Summable (fun n : ℕ ↦ w^(n+1)) := by
  simpa [pow_succ] using (summable_geometric_of_norm_lt_one hw).mul_right w

/-- The indices `n` with `r ∣ n + 1`. -/
def multiplesSet (r : ℕ) : Set ℕ := {n | r ∣ n + 1}

private theorem multipliable_on {w : ℂ} (hw : ‖w‖ < 1) (s : Set ℕ) :
    Multipliable ((fun n : ℕ ↦ 1 - w^(n+1)) ∘ ((↑) : s → ℕ)) := by
  have h := Complex.multipliable_one_add_of_summable ((summable_sub_pow hw).subtype s).neg
  exact h.congr (fun n ↦ by simp [Function.comp_def, sub_eq_add_neg])

/-- The part of Euler's product away from the multiples of `r`. -/
def awayPart (r : ℕ) (w : ℂ) : ℂ := ∏' n : ↑(multiplesSet r)ᶜ, (1 - w^((n:ℕ)+1))

theorem phi_split_r {w : ℂ} (hw : ‖w‖ < 1) {r : ℕ} (hr : 0 < r) :
    phi w = phi (w^r) * awayPart r w := by
  let f : ℕ → ℂ := fun n ↦ 1 - w^(n+1)
  rw [phi, awayPart, ← (multipliable_on hw (multiplesSet r)).tprod_mul_tprod_compl (multipliable_on hw _)]
  congr 1
  have range : multiplesSet r = Set.range (fun k : ℕ ↦ r*k + (r-1)) := by
    ext n
    simp only [multiplesSet, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨m, hm⟩
      rcases m with _ | m
      · omega
      · refine ⟨m, ?_⟩
        rw [Nat.mul_succ] at hm
        generalize r * m = A at hm ⊢
        omega
    · rintro ⟨k, rfl⟩
      exact ⟨k+1, by rw [Nat.mul_succ]; generalize r * k = A; omega⟩
  have inj : Function.Injective (fun k : ℕ ↦ r*k + (r-1)) := by
    intro a b e
    simp only at e
    exact Nat.eq_of_mul_eq_mul_left hr (by omega)
  rw [range]
  change ∏' x : ↑(Set.range (fun k : ℕ ↦ r*k + (r-1))), f x = _
  rw [tprod_range f inj]
  unfold phi
  congr 1
  funext k
  simp only [f]
  rw [show r*k + (r-1) + 1 = r*(k+1) by rw [Nat.mul_succ]; generalize r * k = A; omega, pow_mul]

/-- The primitive `r`-th root of unity `e^{2πi/r}`. -/
def zetaR (r : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / r)

theorem zetaR_primitive {r : ℕ} (hr : 0 < r) : IsPrimitiveRoot (zetaR r) r :=
  Complex.isPrimitiveRoot_exp r hr.ne'

theorem norm_zetaR_pow (r j : ℕ) : ‖zetaR r ^ j‖ = 1 := by
  rw [norm_pow, zetaR, Complex.norm_exp]
  simp

theorem awayPart_twist {r : ℕ} (hr : r.Prime) {w : ℂ} (hw : ‖w‖ < 1) :
    ∏ j ∈ Finset.range r, awayPart r (zetaR r ^ j * w) = awayPart r (w^r) := by
  have hwj (j : ℕ) : ‖zetaR r ^ j * w‖ < 1 := by rw [norm_mul, norm_zetaR_pow, one_mul]; exact hw
  unfold awayPart
  rw [← Multipliable.tprod_finsetProd (f := fun j (n : ↑(multiplesSet r)ᶜ) ↦ 1 - (zetaR r ^ j * w)^((n:ℕ)+1))
    (fun j _ ↦ multipliable_on (hwj j) _)]
  congr 1
  funext n
  have cop : Nat.Coprime ((n:ℕ)+1) r := by
    have hn := n.property
    simp only [multiplesSet, Set.mem_compl_iff, Set.mem_setOf_eq] at hn
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr hn))
  have prim : IsPrimitiveRoot (zetaR r ^ ((n:ℕ)+1)) r := (zetaR_primitive hr.pos).pow_of_coprime _ cop
  have e := prod_one_sub_root hr.pos prim (w^((n:ℕ)+1))
  rw [← pow_mul, mul_comm ((n:ℕ)+1) r, pow_mul] at e
  rw [← e]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]

theorem phi_twist {r : ℕ} (hr : r.Prime) {w : ℂ} (hw : ‖w‖ < 1) :
    (∏ j ∈ Finset.range r, phi (zetaR r ^ j * w)) * phi (w^(r^2)) = phi (w^r)^(r+1) := by
  have hwj (j : ℕ) : ‖zetaR r ^ j * w‖ < 1 := by rw [norm_mul, norm_zetaR_pow, one_mul]; exact hw
  have hwr : ‖w^r‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw hr.ne_zero
  have each (j : ℕ) : phi (zetaR r ^ j * w) = phi (w^r) * awayPart r (zetaR r ^ j * w) := by
    rw [phi_split_r (hwj j) hr.pos, mul_pow, ← pow_mul, mul_comm j, pow_mul, (zetaR_primitive hr.pos).pow_eq_one,
      one_pow, one_mul]
  rw [Finset.prod_congr rfl (fun j _ ↦ each j), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    awayPart_twist hr hw]
  have down := phi_split_r hwr hr.pos
  rw [← pow_mul, ← pow_two] at down
  rw [pow_succ, down]
  ring

/-- The root of unity in the translate identity. -/
def shiftConstant (r : ℕ) : ℂ := ∏ j ∈ Finset.range r, Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) / r) / 24)

theorem qParam_add_frac (r j : ℕ) (z : ℂ) :
    qParam 1 (z + (j:ℂ) / r) = zetaR r ^ j * qParam 1 z := by
  unfold qParam zetaR
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qParam24_add_frac (r j : ℕ) (z : ℂ) :
    qParam 24 (z + (j:ℂ) / r) = Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ) / r) / 24) * qParam 24 z := by
  unfold qParam
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `∏_{j<r} η(z + j/r) · η(r²z) = C_r η(rz)^{r+1}`. -/
theorem eta_twist {r : ℕ} (hr : r.Prime) {z : ℂ} (hz : 0 < z.im) :
    (∏ j ∈ Finset.range r, eta (z + (j:ℂ) / r)) * eta ((r^2 : ℕ) * z) = shiftConstant r * eta (r * z)^(r+1) := by
  have hw : ‖qParam 1 z‖ < 1 := norm_qParam_lt_one one_pos hz
  have key := phi_twist hr hw
  simp only [eta_eq_phi, qParam_add_frac, qParam24_add_frac, qParam_mul]
  rw [Finset.prod_congr rfl (fun j _ ↦ by rw [mul_assoc]), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  unfold shiftConstant
  rw [show ∀ A B P D E : ℂ, A * (B * P) * (D * E) = A * (B * D) * (P * E) from fun _ _ _ _ _ ↦ by ring, key]
  ring

end OggCES.J0.EtaTwistShift
