import OggCES.UpstreamCuspidalClasses

/-! # Averaging a cuspidal representative through a finite action on its poles -/

noncomputable section
namespace OggCES
open AlgebraicCurve J0.UpstreamModular

variable {K E G U : Type*} [Field K] [Field E] [Algebra K E] [Group G] [Group U] [Fintype U]

/-- If the action on poles factors through a finite group U, the order of U
suffices to turn a fixed cuspidal class into the class of a fixed divisor. -/
theorem exists_invariant_cuspidal_multiple (j : E) (ρ : G →* SemilinearAut K E) (χ : G →* U)
    (surj : Function.Surjective χ) (fixedJ : ∀ σ, ρ σ • j = j)
    (factor : ∀ {σ τ}, χ σ = χ τ → ∀ v : Place K E, v.ord j < 0 → ρ σ • v = ρ τ • v)
    (D : Divisor.degZero (K := K) (F := E)) (hd : D ∈ poleDivisors (k := K) j)
    (fixedClass : ∀ σ, ρ σ • Pic0.mk D = Pic0.mk D) :
    ∃ B : Divisor.degZero (K := K) (F := E), B ∈ poleDivisors (k := K) j ∧
      (∀ σ, ρ σ • B.val = B.val) ∧ Pic0.mk B = Fintype.card U • Pic0.mk D := by
  classical
  let lift (u : U) := (surj u).choose
  have residue (u : U) : χ (lift u) = u := (surj u).choose_spec
  let term (u : U) := SemilinearAut.degZeroSMulHom (ρ (lift u)) D
  let B := ∑ u, term u
  have supported (u : U) : term u ∈ poleDivisors (k := K) j := by
    intro v hv
    change (ρ (lift u) • D.val) v = 0
    rw [SemilinearAut.divisor_smul_apply]
    apply hd
    have h := SemilinearAut.ord_smul (ρ (lift u)) ((ρ (lift u))⁻¹ • v) j
    rw [smul_inv_smul, fixedJ] at h
    exact h ▸ hv
  have move {σ τ : G} (same : χ σ = χ τ) : ρ σ • D.val = ρ τ • D.val := by
    rw [SemilinearAut.divisor_smul_def, SemilinearAut.divisor_smul_def]
    apply Finsupp.mapDomain_congr
    intro v hv
    exact factor same v (lt_of_not_ge fun h => (Finsupp.mem_support_iff.mp hv) (hd v h))
  have coeB : B.val = ∑ u, ρ (lift u) • D.val := map_sum (Divisor.degZero (K := K) (F := E)).subtype term Finset.univ
  refine ⟨B, (poleDivisors (k := K) j).sum_mem (fun u _ => supported u), ?_, ?_⟩
  · intro σ
    rw [coeB, Finset.smul_sum]
    calc
      _ = ∑ u : U, ρ (lift (χ σ * u)) • D.val := by
        apply Finset.sum_congr rfl
        intro u _
        rw [← mul_smul, ← map_mul]
        apply move
        rw [map_mul, residue, residue]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft (χ σ)) (fun u => ρ (lift u) • D.val)
  · let π := QuotientAddGroup.mk' ((Divisor.principal (K := K) (F := E)).addSubgroupOf (Divisor.degZero (K := K) (F := E)))
    change π (∑ u, term u) = _
    have each (u : U) : π (term u) = Pic0.mk D :=
      (SemilinearAut.pic0_smul_mk (ρ (lift u)) D).symm.trans (fixedClass (lift u))
    rw [map_sum]
    simp only [each, Finset.sum_const, Finset.card_univ]

end OggCES
