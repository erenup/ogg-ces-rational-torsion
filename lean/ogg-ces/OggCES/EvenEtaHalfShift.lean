import Mathlib.NumberTheory.ModularForms.DedekindEta

/-! # The half-period translate of the Dedekind eta function

`η(z) · η(z + 1/2) · η(4z) = e^{πi/24} · η(2z)³` on the upper half-plane. Writing
`φ(q) = ∏ (1 - qⁿ⁺¹)`, this is the Euler product identity
`φ(q) φ(-q) φ(q⁴) = φ(q²)³`, obtained by splitting each product into even and odd
indices. -/

noncomputable section
namespace OggCES.J0.EtaHalfShift
open Function Periodic ModularForm

/-- Euler's function `∏ (1 - wⁿ⁺¹)`. -/
def phi (w : ℂ) : ℂ := ∏' n : ℕ, (1 - w^(n+1))

private theorem summable_geom_arith {w : ℂ} (hw : ‖w‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ ↦ w^(a*n+b)) := by
  have hwa : ‖w^a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw ha.ne'
  have := (summable_geometric_of_norm_lt_one hwa).mul_left (w^b)
  refine this.congr fun n ↦ ?_
  rw [← pow_mul, ← pow_add, add_comm]

theorem multipliable_sub {w : ℂ} (hw : ‖w‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun n : ℕ ↦ 1 - w^(a*n+b)) := by
  have := Complex.multipliable_one_add_of_summable ((summable_geom_arith hw a b ha).neg)
  simpa [sub_eq_add_neg] using this

theorem multipliable_add {w : ℂ} (hw : ‖w‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun n : ℕ ↦ 1 + w^(a*n+b)) :=
  Complex.multipliable_one_add_of_summable (summable_geom_arith hw a b ha)

private theorem norm_sq_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖w^2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw (by decide)

/-- `φ(w) = ∏ (1 - w^{2k+1}) · φ(w²)`. -/
theorem phi_split {w : ℂ} (hw : ‖w‖ < 1) :
    phi w = (∏' k : ℕ, (1 - w^(2*k+1))) * phi (w^2) := by
  have m1 := multipliable_sub hw 2 1 (by decide)
  have m2 : Multipliable (fun k : ℕ ↦ 1 - w^(2*k+1+1)) := by
    simpa [show ∀ k : ℕ, 2*k+1+1 = 2*k+2 from fun k ↦ rfl] using multipliable_sub hw 2 2 (by decide)
  rw [phi, ← tprod_even_mul_odd (f := fun n : ℕ ↦ 1 - w^(n+1)) m1 m2]
  congr 1
  unfold phi
  congr 1
  funext k
  rw [← pow_mul]
  ring_nf

/-- `φ(-w) = ∏ (1 + w^{2k+1}) · φ(w²)`. -/
theorem phi_neg_split {w : ℂ} (hw : ‖w‖ < 1) :
    phi (-w) = (∏' k : ℕ, (1 + w^(2*k+1))) * phi (w^2) := by
  have m1 : Multipliable (fun k : ℕ ↦ 1 - (-w)^(2*k+1)) := by
    have := multipliable_add hw 2 1 (by decide)
    refine this.congr fun k ↦ ?_
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  have m2 : Multipliable (fun k : ℕ ↦ 1 - (-w)^(2*k+1+1)) := by
    have := multipliable_sub hw 2 2 (by decide)
    refine this.congr fun k ↦ ?_
    rw [Even.neg_pow ⟨k+1, by ring⟩]
  rw [phi, ← tprod_even_mul_odd (f := fun n : ℕ ↦ 1 - (-w)^(n+1)) m1 m2]
  congr 1
  · congr 1
    funext k
    rw [Odd.neg_pow ⟨k, rfl⟩]; ring
  · unfold phi
    congr 1
    funext k
    rw [Even.neg_pow ⟨k+1, by ring⟩, ← pow_mul]
    ring_nf

/-- `φ(w) φ(-w) φ(w⁴) = φ(w²)³`. -/
theorem phi_identity {w : ℂ} (hw : ‖w‖ < 1) :
    phi w * phi (-w) * phi (w^4) = phi (w^2)^3 := by
  have hw2 := norm_sq_lt hw
  have prod : (∏' k : ℕ, (1 - w^(2*k+1))) * (∏' k : ℕ, (1 + w^(2*k+1))) =
      ∏' k : ℕ, (1 - (w^2)^(2*k+1)) := by
    rw [← Multipliable.tprod_mul (multipliable_sub hw 2 1 (by decide)) (multipliable_add hw 2 1 (by decide))]
    congr 1
    funext k
    rw [← pow_mul]
    ring
  have sq := phi_split hw2
  rw [show (w^2)^2 = w^4 by ring] at sq
  rw [phi_split hw, phi_neg_split hw]
  calc (∏' k : ℕ, (1 - w^(2*k+1))) * phi (w^2) * ((∏' k : ℕ, (1 + w^(2*k+1))) * phi (w^2)) * phi (w^4)
      = ((∏' k : ℕ, (1 - w^(2*k+1))) * (∏' k : ℕ, (1 + w^(2*k+1)))) * phi (w^4) * phi (w^2)^2 := by ring
    _ = phi (w^2)^3 := by rw [prod, ← sq]; ring

theorem eta_eq_phi (z : ℂ) : eta z = qParam 24 z * phi (qParam 1 z) := rfl

theorem qParam_add_half (z : ℂ) : qParam 1 (z + 1/2) = -qParam 1 z := by
  unfold qParam
  rw [show 2 * ↑Real.pi * Complex.I * (z + 1/2) / ((1:ℝ):ℂ) =
      2 * ↑Real.pi * Complex.I * z / ((1:ℝ):ℂ) + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

theorem qParam24_add_half (z : ℂ) :
    qParam 24 (z + 1/2) = Complex.exp (Real.pi * Complex.I / 24) * qParam 24 z := by
  unfold qParam
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem qParam_mul (h : ℝ) (k : ℕ) (z : ℂ) : qParam h (k * z) = qParam h z ^ k := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- The half-period identity for the Dedekind eta function. -/
theorem eta_half_shift {z : ℂ} (hz : 0 < z.im) :
    eta z * eta (z + 1/2) * eta (4*z) = Complex.exp (Real.pi * Complex.I / 24) * eta (2*z)^3 := by
  have hw : ‖qParam 1 z‖ < 1 := norm_qParam_lt_one one_pos hz
  have key := phi_identity hw
  rw [eta_eq_phi, eta_eq_phi, eta_eq_phi, eta_eq_phi, qParam_add_half, qParam24_add_half,
    show (4:ℂ) * z = ((4:ℕ):ℂ) * z by norm_num, show (2:ℂ) * z = ((2:ℕ):ℂ) * z by norm_num,
    qParam_mul, qParam_mul, qParam_mul, qParam_mul]
  calc qParam 24 z * phi (qParam 1 z) *
        (Complex.exp (↑Real.pi * Complex.I / 24) * qParam 24 z * phi (-qParam 1 z)) *
        (qParam 24 z ^ 4 * phi (qParam 1 z ^ 4))
      = Complex.exp (↑Real.pi * Complex.I / 24) * qParam 24 z ^ 6 *
          (phi (qParam 1 z) * phi (-qParam 1 z) * phi (qParam 1 z ^ 4)) := by ring
    _ = _ := by rw [key]; ring

end OggCES.J0.EtaHalfShift
