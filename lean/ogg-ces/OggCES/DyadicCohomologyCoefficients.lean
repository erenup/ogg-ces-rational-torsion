import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Torsion

/-! # The two-primary roots of unity as coefficients -/

noncomputable section
namespace OggCES.J0.DyadicCohomology

abbrev Mu := CommGroup.primaryComponent ℂˣ 2

theorem mu_is_two_group : IsPGroup 2 Mu := CommGroup.primaryComponent.isPGroup

theorem mu_has_roots (a : Mu) (n : ℕ) (hn : 0<n) : ∃ b : Mu, b^n=a := by
  obtain ⟨j,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (a.val : ℂ) (show 0<2^j by positivity)
  have nz : v≠0 := by
    intro z
    rw [z,zero_pow (by positivity : 2^j≠0)] at hv
    exact a.val.ne_zero hv.symm
  let u := Units.mk0 v nz
  have hu : u^(2^j)=a.val := Units.ext hv
  obtain ⟨k,hk⟩ := a.property
  let b : Mu := ⟨u,j+k,by rw [pow_add,pow_mul,hu,hk]⟩
  have eqn : b^(2^j)=a := Subtype.ext hu
  let E := mu_is_two_group.powEquiv odd.coprime_two_left
  refine ⟨E.symm b,?_⟩
  rw [hm,mul_comm,pow_mul,← eqn]
  exact congrArg (fun z : Mu ↦ z^(2^j)) (E.apply_symm_apply b)

def muSign : Mu := ⟨-1,1,by norm_num⟩

theorem mu_square_one (a : Mu) (sq : a^2=1) : a=1 ∨ a=muSign := by
  have h : ((a.val:ℂ))^2=1 := congrArg (fun z : Mu ↦ (z.val:ℂ)) sq
  rcases sq_eq_one_iff.mp h with h|h
  · exact Or.inl (Subtype.ext (Units.ext h))
  · exact Or.inr (Subtype.ext (Units.ext h))

end OggCES.J0.DyadicCohomology

