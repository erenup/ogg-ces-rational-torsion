import OggCES.ValuationCenter
import OggCES.RationalOrderTransfer
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! A regular separator for each height-one point in a principal fibre,
and the multiplier of a ramified discrete germ centered at that point. -/

section
noncomputable section
namespace OggCES.J0.OpenPlaceSeparation
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem separator (v : HeightOneSpectrum R) {t : R} (nt : t ≠ 0) (ht : t ∈ v.asIdeal) :
    ∃ b : R, b ≠ 0 ∧ b ∈ v.asIdeal ∧ ∀ u : HeightOneSpectrum R, t ∈ u.asIdeal → b ∈ u.asIdeal → u=v := by
  classical
  have fin : {u : HeightOneSpectrum R | t ∈ u.asIdeal}.Finite := by
    apply (Ideal.finite_factors (I := Ideal.span {t}) (by simpa [Ideal.span_singleton_eq_bot] using nt)).subset
    exact fun _ h ↦ Ideal.dvd_span_singleton.mpr h
  let s := fin.toFinset.erase v
  by_cases empty : s=∅
  · refine ⟨t,nt,ht,fun u hu _ ↦ ?_⟩
    by_contra ne
    have : u ∈ s := Finset.mem_erase.mpr ⟨ne,fin.mem_toFinset.mpr hu⟩
    simp [empty] at this
  · have sep : ¬(v.asIdeal : Set R) ⊆ ⋃ u ∈ (↑s : Set (HeightOneSpectrum R)), (u.asIdeal : Set R) := by
      rw [Ideal.subset_union_prime v v (fun i _ _ _ ↦ i.isPrime)]
      rintro ⟨u,hu,le⟩
      exact (Finset.mem_erase.mp hu).1 (HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top le).symm)
    obtain ⟨b,hb,others⟩ := Set.not_subset.mp sep
    refine ⟨b,?_,hb,fun u hu hbu ↦ ?_⟩
    · intro zero
      obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      exact others (Set.mem_iUnion₂.mpr ⟨u,hu,zero ▸ u.asIdeal.zero_mem⟩)
    · by_contra ne
      exact others (Set.mem_iUnion₂.mpr ⟨u,Finset.mem_erase.mpr ⟨ne,fin.mem_toFinset.mpr hu⟩,hbu⟩)

theorem exists_center_of_small (w : Valuation K ℤᵐ⁰) (bounded : ∀ r : R, w (algebraMap R K r) ≤ 1)
    {t : R} (nt : t ≠ 0) (small : w (algebraMap R K t) < 1) :
    ∃ p : HeightOneSpectrum R, w.IsEquiv (p.valuation K) ∧ ∀ r : R, r ∈ p.asIdeal ↔ w (algebraMap R K r) < 1 := by
  classical
  let j := (algebraMap R K).codRestrict w.valuationSubring.toSubring bounded
  let I := (IsLocalRing.maximalIdeal w.valuationSubring).comap j
  have mem (u : R) : u ∈ I ↔ w (algebraMap R K u) < 1 := w.mem_maximalIdeal_iff
  have ni : I ≠ ⊥ := fun e ↦ nt (Ideal.mem_bot.mp (e ▸ (mem t).mpr small))
  let p : HeightOneSpectrum R := ⟨I,Ideal.comap_isPrime j _,ni⟩
  have nwt : w (algebraMap R K t) ≠ 0 :=
    (map_ne_zero w).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr nt)
  have proper : w.valuationSubring ≠ ⊤ := by
    intro h
    have inv : (algebraMap R K t)⁻¹ ∈ w.valuationSubring := h ▸ trivial
    change w (algebraMap R K t)⁻¹ ≤ 1 at inv
    rw [map_inv₀] at inv
    exact (one_lt_inv_iff₀.mpr ⟨lt_of_le_of_ne zero_le nwt.symm,small⟩).not_ge inv
  have inc : valuationSubringAtPrime K p ≤ w.valuationSubring := by
    intro y hy
    rw [valuationSubringAtPrime_eq_valuationSubring] at hy
    obtain ⟨a,d,hd⟩ := exists_primeCompl_mul_eq_of_integer p y hy
    have wd : w (algebraMap R K d.val) = 1 :=
      le_antisymm (bounded _) (le_of_not_gt (fun h ↦ d.property ((mem _).mpr h)))
    have eqn := congrArg w hd
    rw [map_mul,wd,mul_one] at eqn
    change w y ≤ 1
    exact eqn ▸ bounded a
  exact ⟨p,(Valuation.isEquiv_iff_valuationSubring _ _).mpr
    ((ValuationSubring.eq_of_le_of_ne_top _ inc proper).symm.trans
      (valuationSubringAtPrime_eq_valuationSubring (K := K) p)),mem⟩

theorem order_multiplier {w : Valuation K ℤᵐ⁰} (v : HeightOneSpectrum R) (e : w.IsEquiv (v.valuation K)) :
    ∃ m : ℤ, 0 < m ∧ ∀ x : K, -log (w x) = m * -log (v.valuation K x) := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  have nz : π ≠ 0 := fun h ↦ exp_ne_zero (a := (-1:ℤ)) (hπ.symm.trans (h ▸ map_zero _))
  have n := (map_ne_zero w).mpr nz
  have neg : exp (-1:ℤ) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have small : w π < 1 := e.lt_one_iff_lt_one.mpr (hπ ▸ neg)
  have hn : log (w π) < 0 := by
    apply exp_lt_exp.mp
    simpa only [exp_log n,exp_zero] using small
  refine ⟨-log (w π),by omega,fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  let i := -log (v.valuation K x)
  have nv : v.valuation K x ≠ 0 := (map_ne_zero _).mpr hx
  have ep : v.valuation K (π^i) = v.valuation K x := by simp [hπ,i,exp_log nv]
  have eqn : w (π^i) = w x := le_antisymm ((e _ _).mpr ep.le) ((e _ _).mpr ep.ge)
  rw [← eqn,map_zpow₀,← exp_log n,← exp_zsmul,log_exp]
  simp only [zsmul_eq_mul,Int.cast_id,i,log_exp]
  ring

end OggCES.J0.OpenPlaceSeparation
