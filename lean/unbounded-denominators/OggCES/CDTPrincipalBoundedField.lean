module
public import OggCES.CDTPrincipalBoundedRecognition
public import OggCES.CDTOrbitFractions
public import OggCES.CDTIntegralPrincipalMarks
public import OggCES.CDTWeakCongruenceIntersection
public import OggCES.CDTWeakRelativeDegree

/-! Unconditional bounded denominators for the full rational principal layer,
and its exact intersection with the bounded weak modular field. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier Set Metric

theorem rational_principal_orbit_mem {N : ℕ} (hn : 0<N) {x : PuiseuxAmbient}
    (hx : x ∈ M N) (ho : x ∈ orbitTower) : x ∈ R N := by
  obtain ⟨a,ha,b,hb,am,bm,_,rfl⟩ := principal_orbit_fraction hn hx ho
  exact (R N).div_mem (principal_bounded_mem_weak hn am (polynomial_orbit_holomorphic ha) (polynomial_orbit_bounded ha))
    (principal_bounded_mem_weak hn bm (polynomial_orbit_holomorphic hb) (polynomial_orbit_bounded hb))

/-- At every level, rational Fourier functions fixed by the principal
congruence group belong to the bounded-denominator weak modular field. -/
theorem principal_le_weak (N : ℕ) : M N ≤ R N := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · simp only [M,R,ite_true,le_refl]
  apply (principal_le_iff_orbit hn).mpr
  intro x hx ho
  apply Subfield.closure_mono (Set.union_subset_union_right _ ?_) (principal_orbit_descends hn rfl hx ho)
  exact fun _ h ↦ rational_principal_orbit_mem hn h.1 h.2

theorem weak_inter_tower {N : ℕ} (hn : 0<N) :
    (R N).toSubfield ⊓ tower = (M N).toSubfield :=
  le_antisymm (weak_inter_tower_le hn) (le_inf (principal_le_weak N) (M_le_tower hn))

theorem weak_inter_higher_principal {N k : ℕ} (hn : 0<N) (hk : 0<k) :
    R N ⊓ M (N*k) = M N := weak_inter_principal hn hk (principal_le_weak N)

end OggCES.CDT.WeakFields

