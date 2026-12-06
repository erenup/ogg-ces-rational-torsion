import OggCES.EvenEtaHalfShift

/-! # Half-period products of eta quotients

For `L = 2M` with `M` even and integer exponents `r` on the divisors of `L`,
`∏ η(δu)^{r δ} · ∏ η(δ(u+1/2))^{r δ}` is a root of unity times
`∏_{d ∣ M} η(2du)^{r' d}` with
`r' d = [d odd]·3 r d - [d ≡ 2 mod 4]·r (d/2) + 2 r (2d)`.
This is the eta part of the operator `U₂` of the paper (Lemma U2). -/

noncomputable section
namespace OggCES.J0.EtaHalfShift
open Function Periodic ModularForm

theorem qParam_add_nat (h : ℝ) (hh : h ≠ 0) (w : ℂ) (k : ℕ) :
    qParam h (w + k) = Complex.exp (2 * Real.pi * Complex.I * k / h) * qParam h w := by
  unfold qParam
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring

theorem qParam_one_add_nat (w : ℂ) (k : ℕ) : qParam 1 (w + k) = qParam 1 w := by
  rw [qParam_add_nat 1 one_ne_zero]
  have : Complex.exp (2 * Real.pi * Complex.I * k / ((1:ℝ):ℂ)) = 1 := by
    rw [show 2 * ↑Real.pi * Complex.I * (k:ℂ) / ((1:ℝ):ℂ) = (k:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  rw [this, one_mul]

theorem eta_add_nat (w : ℂ) (k : ℕ) :
    eta (w + k) = Complex.exp (2 * Real.pi * Complex.I * k / 24) * eta w := by
  rw [eta_eq_phi, eta_eq_phi, qParam_one_add_nat, qParam_add_nat 24 (by norm_num)]
  push_cast
  ring

/-- The root of unity in the per-divisor identity. -/
def kappa (δ : ℕ) : ℂ :=
  if Odd δ then Complex.exp (2 * Real.pi * Complex.I * ((δ - 1)/2 : ℕ) / 24) *
      Complex.exp (Real.pi * Complex.I / 24)
    else Complex.exp (2 * Real.pi * Complex.I * (δ / 2 : ℕ) / 24)

/-- The eta factor in the per-divisor identity. -/
def factor (δ : ℕ) (u : ℂ) : ℂ :=
  if Odd δ then eta (2*δ*u)^3 / eta (4*δ*u) else eta (δ*u)^2

theorem kappa_pow (δ : ℕ) : kappa δ ^ 48 = 1 := by
  have e (x : ℂ) (k : ℕ) (h : x = 2 * Real.pi * Complex.I * k / 48) : Complex.exp x ^ 48 = 1 := by
    rw [← Complex.exp_nat_mul, h, show ((48:ℕ):ℂ) * (2 * ↑Real.pi * Complex.I * k / 48) =
      (k:ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I _
  unfold kappa
  split_ifs
  · rw [mul_pow, e _ (2*((δ - 1)/2)) (by push_cast; ring), e (Real.pi * Complex.I / 24) 1 (by push_cast; ring),
      one_mul]
  · exact e _ (2*(δ/2)) (by push_cast; ring)

theorem eta_pair (δ : ℕ) {u : ℂ} (hu : 0 < u.im) (hδ : 0 < δ) :
    eta (δ*u) * eta (δ*(u + 1/2)) = kappa δ * factor δ u := by
  have hδu : 0 < ((δ:ℂ)*u).im := by
    rw [Complex.mul_im]; simp; positivity
  unfold kappa factor
  by_cases h : Odd δ
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos ⟨k, rfl⟩, if_pos ⟨k, rfl⟩, show (2*k+1-1)/2 = k by omega]
    have shift : (((2*k+1 : ℕ) : ℂ) * (u + 1/2)) = (((2*k+1:ℕ):ℂ)*u + 1/2) + (k:ℕ) := by push_cast; ring
    have half := eta_half_shift hδu
    have ne4 : eta (4*(((2*k+1:ℕ):ℂ)*u)) ≠ 0 := by
      apply eta_ne_zero
      change 0 < (4*(((2*k+1:ℕ):ℂ)*u)).im
      rw [Complex.mul_im]; simp; positivity
    have h2 : eta (((2*k+1:ℕ):ℂ)*u) * eta (((2*k+1:ℕ):ℂ)*u + 1/2) =
        Complex.exp (Real.pi * Complex.I / 24) * eta (2*(((2*k+1:ℕ):ℂ)*u))^3 / eta (4*(((2*k+1:ℕ):ℂ)*u)) := by
      rw [eq_div_iff ne4]
      exact half
    rw [shift, eta_add_nat, mul_left_comm, h2,
      show (2:ℂ) * ((2*k+1:ℕ):ℂ) * u = 2 * (((2*k+1:ℕ):ℂ) * u) by ring,
      show (4:ℂ) * ((2*k+1:ℕ):ℂ) * u = 4 * (((2*k+1:ℕ):ℂ) * u) by ring]
    ring
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
    rw [if_neg h, if_neg h]
    have shift : ((δ:ℂ) * (u + 1/2)) = (δ:ℂ)*u + (k:ℕ) := by rw [hk]; push_cast; ring
    rw [shift, eta_add_nat, show δ / 2 = k by omega]
    ring

theorem filter_odd_divisors {M : ℕ} (mp : 0 < M) :
    M.divisors.filter (fun d ↦ Odd d) = (2*M).divisors.filter (fun d ↦ Odd d) := by
  ext δ
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, ho⟩
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr ho) hd, mp.ne'⟩, ho⟩

theorem prod_two_mod_four {β : Type*} [CommMonoid β] {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (F : ℕ → β) :
    ∏ d ∈ M.divisors.filter (fun d ↦ d % 4 = 2), F d =
      ∏ δ ∈ (2*M).divisors.filter (fun d ↦ Odd d), F (2*δ) := by
  symm
  apply Finset.prod_nbij' (fun δ ↦ 2*δ) (fun d ↦ d/2)
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hδ ⊢
    obtain ⟨⟨hd, _⟩, ho⟩ := hδ
    have hdM : δ ∣ M := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr ho) hd
    refine ⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_right.mpr ho).symm two hdM, mp.ne'⟩, ?_⟩
    obtain ⟨k, rfl⟩ := ho
    omega
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdv, _⟩, h4⟩ := hd
    refine ⟨⟨?_, by omega⟩, ⟨d/4, by omega⟩⟩
    exact (Nat.div_dvd_of_dvd (⟨d/2, by omega⟩ : 2 ∣ d)).trans (hdv.trans (dvd_mul_left M 2))
  · intro δ _
    simp
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter] at hd
    omega
  · intro δ _
    rfl

theorem prod_even_divisors {β : Type*} [CommMonoid β] {M : ℕ} (mp : 0 < M) (F : ℕ → β) :
    ∏ d ∈ M.divisors, F (2*d) = ∏ δ ∈ (2*M).divisors.filter (fun d ↦ ¬Odd d), F δ := by
  apply Finset.prod_nbij' (fun d ↦ 2*d) (fun δ ↦ δ/2)
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.mul_dvd_mul_left 2 hd.1, by omega⟩, by simp⟩
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hδ ⊢
    obtain ⟨⟨hd, _⟩, he⟩ := hδ
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he
    refine ⟨?_, mp.ne'⟩
    rw [show (k + k)/2 = k by omega]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp (by rw [show 2*k = k+k by ring]; exact hd)
  · intro d _
    simp
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter] at hδ
    obtain ⟨_, he⟩ := hδ
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp he
    omega
  · intro d _
    rfl


/-- Exponents of the eta product of level `M` in the half-period identity. -/
def lowerExponent (r : ℕ → ℤ) (d : ℕ) : ℤ :=
  (if Odd d then 3 * r d else 0) + -(if d % 4 = 2 then r (d/2) else 0) + 2 * r (2*d)

private theorem im_pos_mul {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : 0 < u.im) : 0 < ((k:ℂ)*u).im := by
  rw [Complex.mul_im]; simp; positivity

private theorem eta_ne {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : 0 < u.im) : eta ((k:ℂ)*u) ≠ 0 :=
  eta_ne_zero (im_pos_mul hk hu)

theorem etaProduct_half {M : ℕ} (mp : 0 < M) (two : 2 ∣ M) (r : ℕ → ℤ) {u : ℂ} (hu : 0 < u.im) :
    (∏ δ ∈ (2*M).divisors, eta (δ*u)^(r δ)) * (∏ δ ∈ (2*M).divisors, eta (δ*(u+1/2))^(r δ)) =
      (∏ δ ∈ (2*M).divisors, kappa δ ^ (r δ)) *
        ∏ d ∈ M.divisors, eta (d*(2*u))^(lowerExponent r d) := by
  rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl (fun δ hδ ↦ by
    rw [← mul_zpow, eta_pair δ hu (Nat.pos_of_mem_divisors hδ)])]
  simp only [mul_zpow, Finset.prod_mul_distrib]
  congr 1
  have expand (d : ℕ) (hd : d ∈ M.divisors) : eta (d*(2*u))^(lowerExponent r d) =
      (if Odd d then eta ((2*d:ℕ)*u)^(3 * r d) else 1) *
        (if d % 4 = 2 then (eta ((2*d:ℕ)*u)^(r (d/2)))⁻¹ else 1) * eta ((2*d:ℕ)*u)^(2 * r (2*d)) := by
    have ne := eta_ne (show 0 < 2*d by have := Nat.pos_of_mem_divisors hd; omega) hu
    rw [show (d:ℂ)*(2*u) = ((2*d:ℕ):ℂ)*u by push_cast; ring, lowerExponent, zpow_add₀ ne, zpow_add₀ ne]
    congr 2
    · split_ifs <;> simp
    · split_ifs <;> simp [zpow_neg]
  rw [Finset.prod_congr rfl expand, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_filter, ← Finset.prod_filter, filter_odd_divisors mp, prod_two_mod_four mp two,
    prod_even_divisors mp (fun δ ↦ eta ((δ:ℕ)*u)^(2 * r δ)),
    ← Finset.prod_filter_mul_prod_filter_not (2*M).divisors (fun δ ↦ Odd δ)]
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have odd_part : ∏ δ ∈ (2*M).divisors.filter (fun δ ↦ Odd δ), factor δ u ^ (r δ) =
      (∏ δ ∈ (2*M).divisors.filter (fun δ ↦ Odd δ), eta ((2*δ:ℕ)*u)^(3 * r δ)) *
        ∏ δ ∈ (2*M).divisors.filter (fun δ ↦ Odd δ), (eta ((2*(2*δ):ℕ)*u)^(r δ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro δ hδ
    have hodd := (Finset.mem_filter.mp hδ).2
    unfold factor
    rw [if_pos hodd, div_zpow, ← zpow_natCast, ← zpow_mul, div_eq_mul_inv,
      show ((2*δ:ℕ):ℂ)*u = 2*δ*u by push_cast; ring, show ((2*(2*δ):ℕ):ℂ)*u = 4*δ*u by push_cast; ring]
    norm_num
  have even_part : ∏ δ ∈ (2*M).divisors.filter (fun δ ↦ ¬Odd δ), factor δ u ^ (r δ) =
      ∏ δ ∈ (2*M).divisors.filter (fun δ ↦ ¬Odd δ), eta ((δ:ℕ)*u)^(2 * r δ) := by
    apply Finset.prod_congr rfl
    intro δ hδ
    unfold factor
    rw [if_neg (Finset.mem_filter.mp hδ).2, ← zpow_natCast, ← zpow_mul]
    norm_num
  rw [odd_part, even_part]

end OggCES.J0.EtaHalfShift
