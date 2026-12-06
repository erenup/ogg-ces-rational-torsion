import OggCES.UpstreamRationalTorsion

/-! # Transfer an open-divisor factorization at one level to its rational Jacobian -/

noncomputable section
namespace OggCES.J0.UpstreamModular

theorem primary_equalities_of_open_factorization {ℓ N : ℕ} [NeZero N] (prime : ℓ.Prime)
    (fac : OggCES.UnitFactorization (FourierDivisor.openDivisor (NeZero.ne N)) ℓ) :
    let J := rationalJZero N
    let P := AddCommGroup.primaryComponent J ℓ
    AddCommGroup.torsion J ⊓ P = geometricCuspidalPoints N ⊓ P ∧
      geometricCuspidalPoints N ⊓ P = rationalCuspidalPoints N ⊓ P := by
  dsimp only
  let e := rationalJacobianEquiv N
  obtain ⟨hg,hr⟩ := CompactChart.three_primary_of_fourier_factorization N (NeZero.ne N) prime fac
  have tor {G : Type} [AddCommGroup G] {x : G} (hx : x ∈ AddCommGroup.primaryComponent G ℓ) :
      x ∈ AddCommGroup.torsion G := by
    obtain ⟨k,hk⟩ := hx
    exact (AddCommGroup.mem_torsion x).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ^k,pow_pos prime.pos k,hk⟩)
  have both (x : rationalJZero N) (hx : x ∈ AddCommGroup.primaryComponent (rationalJZero N) ℓ) :
      x ∈ geometricCuspidalPoints N ∧ x ∈ rationalCuspidalPoints N := by
    have hy : e x ∈ AddCommGroup.primaryComponent _ ℓ := by
      obtain ⟨k,hk⟩ := hx
      exact ⟨k,by rw [← map_nsmul e,hk,map_zero]⟩
    have ge := (SetLike.ext_iff.mp hg (e x)).mp ⟨tor hy,hy⟩
    have ra := (SetLike.ext_iff.mp hr (e x)).mp ge
    exact ⟨(mem_geometricCuspidalPoints N x).mpr ge.1,(mem_rationalCuspidalPoints N x).mpr ra.1⟩
  rw [inf_eq_right.mpr (fun _ h ↦ tor h),
    inf_eq_right.mpr (fun x h ↦ (both x h).1),inf_eq_right.mpr (fun x h ↦ (both x h).2)]
  exact ⟨rfl,rfl⟩

end OggCES.J0.UpstreamModular
