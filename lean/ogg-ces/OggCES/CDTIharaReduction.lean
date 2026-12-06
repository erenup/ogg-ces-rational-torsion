import OggCES.WohlfahrtWidth

/-! Simultaneous realization of a quotient of a bounded-width subgroup of
SL₂(ℤ) and independent reduction modulo a prime away from that width. -/

section
namespace OggCES.CDT.Ihara
open Matrix ModularGroup CongruenceSubgroup
open scoped MatrixGroups

private def upper {k : Type*} [CommRing k] (t : k) : SL(2,k) :=
  ⟨!![1, t; 0, 1], by simp [det_fin_two]⟩

private def lower {k : Type*} [CommRing k] (t : k) : SL(2,k) :=
  ⟨!![1, 0; t, 1], by simp [det_fin_two]⟩

private theorem unipotents_generate {k : Type*} [Field k] (D : Subgroup SL(2,k))
    (hu : ∀ t, upper t ∈ D) (hl : ∀ t, lower t ∈ D) : D = ⊤ := by
  have cell (g : SL(2,k)) (hc : g 1 0 ≠ 0) : g ∈ D := by
    let x := (g 0 0 - 1) / g 1 0
    let y := (g 1 1 - 1) / g 1 0
    have hdet := g.det_coe
    rw [det_fin_two] at hdet
    have fac : upper x * lower (g 1 0) * upper y = g := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change (!![1,x;0,1] * !![1,0;g 1 0,1] * !![1,y;0,1]) i j = g i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, x, y]
        <;> field_simp [hc] <;> first | linear_combination hdet | linear_combination (g 1 0) * hdet | ring
    exact fac ▸ D.mul_mem (D.mul_mem (hu x) (hl _)) (hu y)
  apply eq_top_iff.mpr
  intro g _
  by_cases hc : g 1 0 = 0
  · have hdet := g.det_coe
    rw [det_fin_two] at hdet
    have ha : g 0 0 ≠ 0 := by
      intro h
      simp [hc, h] at hdet
    have hb : (lower (1:k) * g) 1 0 ≠ 0 := by
      change (!![1,0;(1:k),1] * g.val) 1 0 ≠ 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    simpa using D.mul_mem (D.inv_mem (hl (1:k))) (cell _ hb)
  · exact cell g hc

/-- Entrywise reduction of an integral unimodular matrix. -/
abbrev reduction (p : ℕ) : SL(2,ℤ) →* SL(2,ZMod p) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

private theorem upper_reduction (p m : ℕ) : reduction p (T^m) = upper (m:ZMod p) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [SL_reduction_mod_hom_val, ← zpow_natCast, coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [upper]

/-- Conjugating an integral upper unipotent by S gives a lower unipotent. -/
theorem conjugate_T_entries (n : ℤ) :
    (S * T^n * S⁻¹).val = !![1, 0; -n, 1] := by
  change S.val * (T^n).val * (S⁻¹).val = _
  rw [coe_T_zpow, show (S⁻¹).val = !![0, 1; -1, 0] by decide]
  change !![0, -1; 1, 0] * !![1, n; 0, 1] * !![0, 1; -1, 0] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem lower_reduction (p m : ℕ) : reduction p (S*T^m*S⁻¹) = lower (-(m:ZMod p)) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [SL_reduction_mod_hom_val, ← zpow_natCast]
  change (((S * T^(m : ℤ) * S⁻¹).val i j : ℤ) : ZMod p) = _
  rw [conjugate_T_entries]
  fin_cases i <;> fin_cases j <;> simp [lower]

/-- A subgroup of common cusp period `n` reduces onto all of SL₂(𝔽ₚ) at a
prime not dividing `n`. This also applies to noncongruence subgroups. -/
theorem reduction_eq_top {p n : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    (H : Subgroup SL(2,ℤ)) (hn : cuspWidth H ∣ n) : H.map (reduction p) = ⊤ := by
  have hn' : (n:ZMod p) ≠ 0 := fun h ↦ hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have lift' (t : ZMod p) : ∃ m : ℕ, ((n*m:ℕ):ZMod p) = t := by
    refine ⟨(t/n).val, ?_⟩
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    field_simp
  apply unipotents_generate
  · intro t
    obtain ⟨m, hm⟩ := lift' t
    have hw := (width_dvd_iff H (n*m)).mp (dvd_trans hn (dvd_mul_right _ _)) 1
    exact ⟨T^(n*m), by simpa using hw, (upper_reduction p _).trans (congrArg upper hm)⟩
  · intro t
    obtain ⟨m, hm⟩ := lift' (-t)
    have hw := (width_dvd_iff H (n*m)).mp (dvd_trans hn (dvd_mul_right _ _)) S
    exact ⟨_, hw, (lower_reduction p _).trans (by rw [hm, neg_neg])⟩

/-- The full quotient coordinate and the reduction coordinate can be prescribed
independently. In CDT the quotient is a monodromy group and `H` is its kernel. -/
theorem simultaneous_lift {p n : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    {H G : Subgroup SL(2,ℤ)} (hHG : H ≤ G) (hn : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ h : H, f ⟨h.val, hHG h.property⟩ = 1)
    (s : Q) (b : SL(2,ZMod p)) : ∃ g : G, f g = s ∧ reduction p g.val = b := by
  obtain ⟨a, ha⟩ := hf s
  have hm : b * (reduction p a.val)⁻¹ ∈ H.map (reduction p) := by
    rw [reduction_eq_top hp H hn]
    exact Subgroup.mem_top _
  obtain ⟨h, hh, ehr⟩ := hm
  let h' : G := ⟨h, hHG hh⟩
  refine ⟨h' * a, ?_, ?_⟩
  · rw [map_mul, show f h' = 1 from hker ⟨h, hh⟩, one_mul, ha]
  · change reduction p (h * a.val) = b
    rw [map_mul, ehr, inv_mul_cancel_right]

/-- CDT's edge subgroup at `p` realizes every quotient value together with
any prescribed element of the upper triangular Borel modulo `p`. -/
theorem edge_borel_lift {p n : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    {H G : Subgroup SL(2,ℤ)} (hHG : H ≤ G) (hn : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ h : H, f ⟨h.val, hHG h.property⟩ = 1)
    (s : Q) (b : SL(2,ZMod p)) (hb : b 1 0 = 0) :
    ∃ g : G, g.val ∈ Gamma0 p ∧ f g = s ∧ reduction p g.val = b := by
  obtain ⟨g, h₁, h₂⟩ := simultaneous_lift hp hHG hn f hf hker s b
  refine ⟨g, Gamma0_mem.mpr ?_, h₁, h₂⟩
  change reduction p g.val 1 0 = 0
  rw [h₂, hb]

/-- Restriction to the principal level `p` kernel retains surjectivity. -/
theorem principal_lift {p n : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    {H G : Subgroup SL(2,ℤ)} (hHG : H ≤ G) (hn : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] (f : G →* Q) (hf : Function.Surjective f)
    (hker : ∀ h : H, f ⟨h.val, hHG h.property⟩ = 1)
    (s : Q) : ∃ g : G, g.val ∈ Gamma p ∧ f g = s := by
  obtain ⟨g, h₁, h₂⟩ := simultaneous_lift hp hHG hn f hf hker s 1
  exact ⟨g, h₂, h₁⟩

end OggCES.CDT.Ihara
