module

public import OggCES.CDTArithmeticCSP
public import OggCES.CDTWohlfahrtCriterion

/-! The nonabelian paired degeneracy surjectivity of CDT, Lemma 4.4.1. -/

@[expose] public section

namespace OggCES.CDT.Ihara

open OggCES.J0 CongruenceSubgroup Matrix
open scoped MatrixGroups

/-- Both edge projections are jointly surjective on each finite monodromy quotient
whose kernel contains a subgroup of cusp width dividing the principal level. -/
theorem pair_surjective {n p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (hw : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (hk : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1) :
    Function.Surjective ((f.comp (vertexMap (p := p) false)).prod
      (f.comp (vertexMap (p := p) true))) := by
  by_contra failure
  obtain ⟨D, _, _, φ, _, hφ⟩ := arithmetic_noncongruence_obstruction hp hH hw f hf hk failure
  have prime : p.Prime := Fact.out
  let _ : NeZero n := ⟨fun hn ↦ hp (hn ▸ dvd_zero _)⟩
  let A := (arithmeticReduction (prime.coprime_iff_not_dvd.mpr hp)).ker
  let K := φ.ker.map A.subtype
  let _ : K.FiniteIndex := Subgroup.finiteIndex_iff.mpr (by
    rw [show K.index = _ from Subgroup.index_map_subtype φ.ker]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite)
  obtain ⟨m, hm, cop, hK⟩ := arithmeticCSP K
  obtain ⟨g, hg, hn⟩ := hφ hm cop
  obtain ⟨a, ha, e⟩ := hK hg
  exact hn ((congrArg φ (Subtype.ext e : a = g)).symm.trans ha)

end OggCES.CDT.Ihara
