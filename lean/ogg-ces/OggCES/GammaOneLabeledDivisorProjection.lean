import OggCES.GammaOneYangOrbitLabels

/-! # The projected divisor lattice in explicit signed cusp coordinates -/

noncomputable section
namespace OggCES.J1.Cuspidal

open ModularCurve AlgebraicCurve OggCES.J1.Yang
variable {N : ℕ} [NeZero N] {ι : Type*}

/-- The integer vector of coefficients on an indexed list of signed cusp labels. -/
def labeledYangOrders (odd : Odd N) (L : ι → ProperCuspLabel N) : exponentLattice N →+ (ι → ℤ) :=
  (cuspOrbitProjection (fun i ↦ (L i).val.cusp)).comp (yangDivisor odd)

/-- Membership in the actual projected principal lattice is given by the
Bernoulli equations with denominators cleared. -/
theorem mem_labeledYangOrders (large : 5 ≤ N) (odd : Odd N) (L : ι → ProperCuspLabel N) (v : ι → ℤ) :
    v ∈ (labeledYangOrders odd L).range ↔ ∃ m : exponentLattice N, ∀ i,
      12*((L i).val.denominator:ℤ)*v i = cuspNumerator N (L i).val.denominator (L i).val.numerator m.val := by
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨m,fun i ↦ label_yangDivisor_order large odd _ m⟩
  · rintro ⟨m,eqn⟩
    refine ⟨m,funext fun i ↦ ?_⟩
    have dp : 0 < (L i).val.denominator := by have := (L i).val.small; omega
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (12:ℤ) ≠ 0) (Int.natCast_ne_zero.mpr dp.ne'))
    exact (label_yangDivisor_order large odd _ m).trans (eqn i).symm

private theorem projection_label (cop : N.Coprime 6) (l : ProperCuspLabel N) (D : invariantPoleDivisors N) :
    nonrationalOrbitProjection N D (properLabelOrbit cop l) = D.val.val l.val.cusp.val := by
  let q := properLabelOrbit cop l
  let w : NonrationalCusp N := ⟨l.val.cusp,fun fixed ↦ l.property ((label_fixed_iff_denominator cop l.val).mp fixed)⟩
  obtain ⟨σ,e⟩ : cuspConjugate N (orbitRepresentative q).val w.val.val :=
    Quotient.mk_out (s:=nonrationalCuspSetoid N) w
  have z := SemilinearAut.divisor_smul_apply_smul (arithmeticGalois (x1FunctionField N) σ) D.val.val (orbitRepresentative q).val
  rw [D.property.2 σ,e] at z
  exact z.symm

/-- Proper signed reduced fractions give a Bernoulli presentation of the
quotient Cʳᵃᵗ(N)/C∞(N) of the actual Jacobian. -/
def labeledYangQuotientEquiv (large : 5 ≤ N) (odd : Odd N) (cop : N.Coprime 12)
    (L : ι → ProperCuspLabel N) (bij : Function.Bijective L) :
    rationalCuspidalQuotient N ≃+ (ι → ℤ) ⧸ (labeledYangOrders odd L).range := by
  have six : N.Coprime 6 := cop.of_dvd_right (by decide : 6 ∣ 12)
  let b := (Equiv.ofBijective L bij).trans (Equiv.ofBijective (properLabelOrbit six) (properLabelOrbit_bijective large odd six))
  let E := AddEquiv.arrowCongr b.symm (AddEquiv.refl ℤ)
  have same : E.toAddMonoidHom.comp (nonrationalOrbitProjection N) = cuspOrbitProjection (fun i ↦ (L i).val.cusp) := by
    ext D i
    exact projection_label six (L i) D
  apply (projectedYangCuspidalEquiv odd cop).trans (QuotientAddGroup.congr _ _ E ?_)
  rw [AddSubgroup.map_map]
  change (yangDivisor odd).range.map (E.toAddMonoidHom.comp (nonrationalOrbitProjection N)) = _
  rw [same,AddMonoidHom.map_range]
  rfl

end OggCES.J1.Cuspidal

