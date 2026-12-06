import OggCES.CDTWeakModularFields
import OggCES.MarkedTowerGeneration
import OggCES.SupportedCoefficientField
import OggCES.LevelOneTowerFixedField

/-! Rational Fourier coefficients descend the full principal level after extension
of its field of constants. The trace-dual decomposition uses one finite Galois
coefficient field for the whole Fourier series. -/

section
noncomputable section

namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier CongruenceSubgroup
open scoped MatrixGroups
set_option maxHeartbeats 2500000

def algebraicConstantSeries : Set PuiseuxAmbient :=
  Set.range (fun c : algebraicConstants ↦ HahnSeries.C (c:ℂ))

theorem constant_mem_principal (m : ℕ+) (c : algebraicConstants) :
    HahnSeries.C (c:ℂ) ∈ principalAmbient m := by
  have co : HahnSeries.C (c:ℂ) ∈ algebraicJField :=
    Subfield.subset_closure (Or.inl ⟨c,rfl⟩)
  rw [← levelOne_fixed_field] at co
  obtain ⟨a,ha,e⟩ := co
  exact ⟨a,fun g _ ↦ ha g trivial,e⟩

/-- An orbit function at principal level descends using rational elements of the orbit field itself. -/
theorem principal_orbit_descends {N : ℕ} (hn : 0 < N) {m : ℕ+} (em : (m:ℕ)=2*N)
    {x : tower} (hx : x ∈ principalFixed m) (orb : x.val ∈ orbitTower) :
    x.val ∈ Subfield.closure (algebraicConstantSeries ∪ ((M N : Set PuiseuxAmbient) ∩ (orbitTower : Set PuiseuxAmbient))) := by
  classical
  let _ : IsAlgClosure ℚ algebraicConstants := algebraicClosure.isAlgClosure ℚ ℂ
  let _ : Normal ℚ algebraicConstants := IsAlgClosure.normal _ _
  let v : orbitTower := ⟨x.val,orb⟩
  let S := FiniteArithmeticSupport.ofPoints {v}
  obtain ⟨C,_,all⟩ := S.common_coefficient_field ∅
  let _ : IsGalois ℚ C.toIntermediateField := C.isGalois
  have hc (q : ℚ) : orbitCoefficient v q ∈ C.toIntermediateField :=
    all v (FiniteArithmeticSupport.mem_ofPoints (Finset.mem_singleton_self v)) q
  let a (q : ℚ) : C := ⟨orbitCoefficient v q,hc q⟩
  let ι : C →ₐ[ℚ] ℂ := algebraicConstants.val.comp C.toIntermediateField.val
  let lift (s : C ≃ₐ[ℚ] C) := s.liftNormal algebraicConstants
  let conj (s : C ≃ₐ[ℚ] C) := coefficientEquiv (complexLift (lift s)).toRingEquiv x.val
  have cg (s : C ≃ₐ[ℚ] C) (q : ℚ) : (conj s).coeff q = ι (s (a q)) := by
    change complexLift (lift s) (orbitCoefficient v q) = _
    rw [complexLift_agrees]
    exact congrArg Subtype.val (s.liftNormal_commutes algebraicConstants (a q))
  let T (b : C) : PuiseuxAmbient := ∑ s : C ≃ₐ[ℚ] C, HahnSeries.C (ι (s b)) * conj s
  have cf (b : C) (q : ℚ) : (T b).coeff q = (Algebra.trace ℚ C (b*a q) : ℂ) := by
    simp only [T,HahnSeries.coeff_sum,HahnSeries.C_mul_eq_smul,HahnSeries.coeff_smul,smul_eq_mul,cg]
    calc
      _ = ∑ s : C ≃ₐ[ℚ] C, ι (s (b*a q)) := Finset.sum_congr rfl (fun s _ ↦ by simp)
      _ = _ := by rw [← map_sum, ← trace_eq_sum_automorphisms, ι.commutes]; rfl
  have tM (b : C) : T b ∈ M N := by
    rw [M,if_neg hn.ne']
    constructor
    · change T b ∈ (slashFixed (Gamma (2*N))).map tower.subtype
      rw [← em]
      exact (principalAmbient m).sum_mem fun s _ ↦ (principalAmbient m).mul_mem
        (constant_mem_principal m ((s b : C):algebraicConstants)) (principal_stable m (lift s) hx)
    · apply Subfield.mem_iInf.mpr
      intro σ
      apply HahnSeries.ext
      funext q
      change σ ((T b).coeff q) = (T b).coeff q
      rw [cf,map_ratCast]
  let basis := Module.finBasis ℚ C
  have reconstruct : (∑ i, HahnSeries.C (ι (basis.traceDual i)) * T (basis i)) = x.val := by
    apply HahnSeries.ext
    funext q
    simp only [HahnSeries.coeff_sum,HahnSeries.C_mul_eq_smul,HahnSeries.coeff_smul,smul_eq_mul,cf]
    change _ = ι (a q)
    have eqn := congrArg ι (basis.traceDual.sum_repr (a q))
    simpa [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.smul_def, mul_comm] using eqn
  rw [← reconstruct]
  apply Subfield.sum_mem
  intro i _
  refine Subfield.mul_mem _ (Subfield.subset_closure (Or.inl ⟨((basis.traceDual i : C):algebraicConstants),rfl⟩))
    (Subfield.subset_closure (Or.inr ⟨tM _,?_⟩))
  exact orbitTower.sum_mem fun s _ ↦ orbitTower.mul_mem
    (Subfield.subset_closure (Or.inl ⟨((s (basis i) : C):algebraicConstants),rfl⟩))
    (orbitTower_stable (complexLift (lift s)) orb)

/-- Extending the constants of the rational principal-level Fourier field to
the algebraic numbers recovers the full level in the arithmetic Fourier tower. -/
theorem principal_rational_descent {N : ℕ} (hn : 0 < N) :
    principalAmbient ⟨2*N,by positivity⟩ =
      Subfield.closure (algebraicConstantSeries ∪ (M N : Set PuiseuxAmbient)) := by
  classical
  let m : ℕ+ := ⟨2*N,by positivity⟩
  let D := Subfield.closure (algebraicConstantSeries ∪ (M N : Set PuiseuxAmbient))
  apply le_antisymm
  · suffices h : principalFixed m ≤ D.comap tower.subtype from by
      rintro _ ⟨x,hx,rfl⟩
      exact h hx
    rw [principal_generation]
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · apply Subfield.closure_mono (Set.union_subset_union_right _ Set.inter_subset_left)
      exact principal_orbit_descends hn (m:=m) rfl hx.1 hx.2
    · change x.val ∈ Subfield.closure (algebraicConstantSeries ∪ (M N : Set PuiseuxAmbient))
      refine Subfield.subset_closure (Or.inr ?_)
      change x.val ∈ M N
      rw [M,if_neg hn.ne']
      constructor
      · refine ⟨x,?_,rfl⟩
        change x ∈ principalFixed m
        rw [principal_generation]
        exact Subfield.subset_closure (Or.inr hx)
      · exact Subfield.mem_iInf.mpr fun σ ↦ principalMarks_fixed hx σ
  · apply Subfield.closure_le.mpr
    rintro x (⟨c,rfl⟩|hx)
    · exact constant_mem_principal m c
    · change x ∈ M N at hx
      rw [M,if_neg hn.ne'] at hx
      exact hx.1

end OggCES.CDT.WeakFields
