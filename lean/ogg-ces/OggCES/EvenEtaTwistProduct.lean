import OggCES.EvenEtaTwistShift
import OggCES.EvenEtaProductHalf

/-! # Products of `r` translates of eta quotients

For a prime `r`, `r ∣ M`, and integer exponents `e` on the divisors of `rM`,
`∏_{j mod r} ∏_δ η(δ(u + j/r))^{e δ}` is a root of unity times `∏_{d ∣ M} η(d(ru))^{e' d}` with
`e' d = [r ∤ d](r+1) e d - [r ∣ d, r ∤ d/r] e (d/r) + r e (rd)`.
This is the eta part of the operator `g ↦ g^{(r)}` of the paper (Lemma opstw(b)). -/

noncomputable section
namespace OggCES.J0.EtaTwistShift
open Function Periodic ModularForm OggCES.J0.EtaHalfShift

/-- The root of unity in the per-divisor identity. -/
def kappaR (r : ℕ) [NeZero r] (δ : ℕ) : ℂ :=
  if r ∣ δ then ∏ j : ZMod r, Complex.exp (2 * Real.pi * Complex.I * ((δ / r * j.val : ℕ) : ℂ) / 24)
  else (∏ j : ZMod r, Complex.exp (2 * Real.pi * Complex.I * ((δ * j.val / r : ℕ) : ℂ) / 24)) * shiftConstant r

/-- The eta factor in the per-divisor identity. -/
def factorR (r δ : ℕ) (u : ℂ) : ℂ :=
  if r ∣ δ then eta (δ*u)^r else eta (r*δ*u)^(r+1) / eta (r^2*δ*u)

private theorem im_pos_mul' {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : 0 < u.im) : 0 < ((k:ℂ)*u).im := by
  rw [Complex.mul_im]; simp; positivity

theorem prod_zmod_range {r : ℕ} [NeZero r] (hr : 0 < r) (f : ℕ → ℂ) :
    ∏ j : ZMod r, f j.val = ∏ k ∈ Finset.range r, f k := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  exact Fin.prod_univ_eq_prod_range f (n+1)

theorem eta_r_product {r : ℕ} [Fact r.Prime] (δ : ℕ) {u : ℂ} (hu : 0 < u.im) (hδ : 0 < δ) :
    ∏ j : ZMod r, eta (δ * (u + (j.val:ℂ)/r)) = kappaR r δ * factorR r δ u := by
  have hr : r.Prime := Fact.out
  have rp := hr.pos
  have hδu : 0 < ((δ:ℂ)*u).im := im_pos_mul' hδ hu
  unfold kappaR factorR
  by_cases h : r ∣ δ
  · rw [if_pos h, if_pos h]
    obtain ⟨k, rfl⟩ := h
    have shift (j : ZMod r) : ((r*k : ℕ) : ℂ) * (u + (j.val:ℂ)/r) = ((r*k : ℕ):ℂ)*u + ((r*k/r*j.val : ℕ) : ℂ) := by
      rw [Nat.mul_div_cancel_left _ rp]
      have rc : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
      push_cast
      field_simp
    simp_rw [shift, eta_add_nat]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  · rw [if_neg h, if_neg h]
    have hδ0 : (δ : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact h
    have shift (j : ZMod r) : (δ : ℂ) * (u + (j.val:ℂ)/r) =
        ((δ:ℂ)*u + (((δ : ZMod r) * j).val : ℂ)/r) + ((δ * j.val / r : ℕ) : ℂ) := by
      have v : ((δ : ZMod r) * j).val = δ * j.val % r := by
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      rw [v]
      have split := Nat.mod_add_div (δ * j.val) r
      have rc : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
      have this : ((δ * j.val % r : ℕ) : ℂ) + (r:ℂ) * ((δ * j.val / r : ℕ) : ℂ) = (δ:ℂ) * (j.val : ℂ) := by
        exact_mod_cast split
      have hj : (δ:ℂ) * (j.val:ℂ) / r = ((δ * j.val % r : ℕ) : ℂ) / r + ((δ * j.val / r : ℕ) : ℂ) := by
        rw [← this, add_div, mul_div_cancel_left₀ _ rc]
      calc (δ : ℂ) * (u + (j.val:ℂ)/r) = (δ:ℂ)*u + (δ:ℂ) * (j.val:ℂ) / r := by ring
        _ = _ := by rw [hj]; ring
    simp_rw [shift, eta_add_nat]
    rw [Finset.prod_mul_distrib]
    have perm : ∏ j : ZMod r, eta ((δ:ℂ)*u + (((δ : ZMod r) * j).val : ℂ)/r) =
        ∏ j : ZMod r, eta ((δ:ℂ)*u + (j.val : ℂ)/r) :=
      Equiv.prod_comp (Equiv.mulLeft₀ (δ : ZMod r) hδ0) (fun j ↦ eta ((δ:ℂ)*u + (j.val : ℂ)/r))
    rw [perm, prod_zmod_range rp (fun k ↦ eta ((δ:ℂ)*u + (k : ℂ)/r))]
    have key := eta_twist hr hδu
    have ne : eta (((r^2 : ℕ) : ℂ) * ((δ:ℂ)*u)) ≠ 0 := eta_ne_zero (by
      rw [← mul_assoc]; exact_mod_cast im_pos_mul' (by positivity : 0 < r^2*δ) hu)
    have key' := eq_div_of_mul_eq ne key
    rw [show (r:ℂ)*δ*u = r * ((δ:ℂ)*u) by ring, show (r:ℂ)^2*δ*u = ((r^2 : ℕ) : ℂ) * ((δ:ℂ)*u) by push_cast; ring,
      key']
    ring


/-! ### Regrouping over the divisors -/

theorem filter_coprime_divisors {r M : ℕ} (hr : r.Prime) (mp : 0 < M) :
    M.divisors.filter (fun d ↦ ¬ r ∣ d) = (r*M).divisors.filter (fun d ↦ ¬ r ∣ d) := by
  ext δ
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd r, Nat.mul_ne_zero hr.ne_zero mp.ne'⟩, ho⟩
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨⟨Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr ho))) hd,
      mp.ne'⟩, ho⟩

theorem prod_twice_divisors {β : Type*} [CommMonoid β] {r M : ℕ} (hr : r.Prime) (mp : 0 < M) (rM : r ∣ M)
    (F : ℕ → β) :
    ∏ d ∈ M.divisors.filter (fun d ↦ r ∣ d ∧ ¬ r ∣ d / r), F d =
      ∏ δ ∈ (r*M).divisors.filter (fun d ↦ ¬ r ∣ d), F (r*δ) := by
  symm
  apply Finset.prod_nbij' (fun δ ↦ r*δ) (fun d ↦ d/r)
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hδ ⊢
    obtain ⟨⟨hd, _⟩, ho⟩ := hδ
    have cop : Nat.Coprime δ r := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).mpr ho)
    have hdM : δ ∣ M := cop.dvd_of_dvd_mul_left hd
    refine ⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd cop.symm rM hdM, mp.ne'⟩, dvd_mul_right r δ, ?_⟩
    rwa [Nat.mul_div_cancel_left _ hr.pos]
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdv, _⟩, ⟨k, rfl⟩, h2⟩ := hd
    rw [Nat.mul_div_cancel_left _ hr.pos] at h2 ⊢
    exact ⟨⟨(dvd_mul_left k r).trans (hdv.trans (dvd_mul_left M r)), Nat.mul_ne_zero hr.ne_zero mp.ne'⟩, h2⟩
  · intro δ _
    simp [Nat.mul_div_cancel_left _ hr.pos]
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter] at hd
    obtain ⟨_, ⟨k, rfl⟩, _⟩ := hd
    simp [Nat.mul_div_cancel_left _ hr.pos]
  · intro δ _
    rfl

theorem prod_mul_divisors {β : Type*} [CommMonoid β] {r M : ℕ} (rp : 0 < r) (mp : 0 < M) (F : ℕ → β) :
    ∏ d ∈ M.divisors, F (r*d) = ∏ δ ∈ (r*M).divisors.filter (fun d ↦ r ∣ d), F δ := by
  apply Finset.prod_nbij' (fun d ↦ r*d) (fun δ ↦ δ/r)
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
    exact ⟨⟨Nat.mul_dvd_mul_left r hd.1, Nat.mul_ne_zero rp.ne' mp.ne'⟩, dvd_mul_right r d⟩
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hδ ⊢
    obtain ⟨⟨hd, _⟩, ⟨k, rfl⟩⟩ := hδ
    rw [Nat.mul_div_cancel_left _ rp]
    exact ⟨(Nat.mul_dvd_mul_iff_left rp).mp hd, mp.ne'⟩
  · intro d _
    simp [Nat.mul_div_cancel_left _ rp]
  · intro δ hδ
    simp only [Finset.mem_coe, Finset.mem_filter] at hδ
    obtain ⟨_, ⟨k, rfl⟩⟩ := hδ
    simp [Nat.mul_div_cancel_left _ rp]
  · intro d _
    rfl

/-- Exponents of the eta product of level `M` in the translate identity. -/
def twistExponent (r : ℕ) (e : ℕ → ℤ) (d : ℕ) : ℤ :=
  (if r ∣ d then 0 else ((r:ℤ)+1) * e d) + -(if r ∣ d ∧ ¬ r ∣ d / r then e (d/r) else 0) + r * e (r*d)

private theorem eta_ne' {k : ℕ} (hk : 0 < k) {u : ℂ} (hu : 0 < u.im) : eta ((k:ℂ)*u) ≠ 0 :=
  eta_ne_zero (im_pos_mul' hk hu)

theorem etaProduct_twist {r M : ℕ} [Fact r.Prime] (mp : 0 < M) (rM : r ∣ M) (e : ℕ → ℤ) {u : ℂ}
    (hu : 0 < u.im) :
    ∏ j : ZMod r, ∏ δ ∈ (r*M).divisors, eta (δ*(u + (j.val:ℂ)/r))^(e δ) =
      (∏ δ ∈ (r*M).divisors, kappaR r δ ^ (e δ)) * ∏ d ∈ M.divisors, eta (d*(r*u))^(twistExponent r e d) := by
  have hr : r.Prime := Fact.out
  have rp := hr.pos
  rw [Finset.prod_comm]
  rw [Finset.prod_congr rfl (fun δ hδ ↦ by
    rw [Finset.prod_zpow, eta_r_product δ hu (Nat.pos_of_mem_divisors hδ)])]
  simp only [mul_zpow, Finset.prod_mul_distrib]
  congr 1
  have expand (d : ℕ) (hd : d ∈ M.divisors) : eta (d*(r*u))^(twistExponent r e d) =
      (if r ∣ d then 1 else eta ((r*d:ℕ)*u)^(((r:ℤ)+1) * e d)) *
        (if r ∣ d ∧ ¬ r ∣ d / r then (eta ((r*d:ℕ)*u)^(e (d/r)))⁻¹ else 1) *
          eta ((r*d:ℕ)*u)^((r:ℤ) * e (r*d)) := by
    have ne := eta_ne' (show 0 < r*d by have := Nat.pos_of_mem_divisors hd; positivity) hu
    rw [show (d:ℂ)*(r*u) = ((r*d:ℕ):ℂ)*u by push_cast; ring, twistExponent, zpow_add₀ ne, zpow_add₀ ne]
    congr 2
    · split_ifs <;> simp
    · split_ifs <;> simp [zpow_neg]
  rw [Finset.prod_congr rfl expand, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, mul_one]
  rw [filter_coprime_divisors hr mp, prod_twice_divisors hr mp rM,
    prod_mul_divisors rp mp (fun δ ↦ eta ((δ:ℕ)*u)^((r:ℤ) * e (δ))),
    ← Finset.prod_filter_mul_prod_filter_not (r*M).divisors (fun δ ↦ r ∣ δ)]
  simp only [Nat.mul_div_cancel_left _ rp]
  have notdiv : ∏ δ ∈ (r*M).divisors.filter (fun δ ↦ ¬ r ∣ δ), factorR r δ u ^ (e δ) =
      (∏ δ ∈ (r*M).divisors.filter (fun δ ↦ ¬ r ∣ δ), eta ((r*δ:ℕ)*u)^(((r:ℤ)+1) * e δ)) *
        ∏ δ ∈ (r*M).divisors.filter (fun δ ↦ ¬ r ∣ δ), (eta ((r*(r*δ):ℕ)*u)^(e δ))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro δ hδ
    have nd := (Finset.mem_filter.mp hδ).2
    unfold factorR
    rw [if_neg nd, div_zpow, ← zpow_natCast, ← zpow_mul, div_eq_mul_inv,
      show ((r*δ:ℕ):ℂ)*u = r*δ*u by push_cast; ring, show ((r*(r*δ):ℕ):ℂ)*u = r^2*δ*u by push_cast; ring]
    push_cast
    ring_nf
  have div : ∏ δ ∈ (r*M).divisors.filter (fun δ ↦ r ∣ δ), factorR r δ u ^ (e δ) =
      ∏ δ ∈ (r*M).divisors.filter (fun δ ↦ r ∣ δ), eta ((δ:ℕ)*u)^((r:ℤ) * e δ) := by
    apply Finset.prod_congr rfl
    intro δ hδ
    unfold factorR
    rw [if_pos (Finset.mem_filter.mp hδ).2, ← zpow_natCast, ← zpow_mul, mul_comm]
  rw [notdiv, div]
  ring

end OggCES.J0.EtaTwistShift
