import OggCES.GammaZeroSignedCuspidalClasses

/-! # Integral division of signed cuspidal divisors at squarefree level -/

noncomputable section
namespace OggCES.J0.AtkinLehnerSigns
open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "E" => modularFunctionFieldBar N
local notation "A" => Cuspidal.rationalDivisors N

/-- Divisibility of a signed integral cuspidal divisor can be tested at
infinity. The integral quotient has the same signs and is rational. -/
theorem signed_divisor_multiple_of_infinity (level : Squarefree N) (e : exactPrimes N → Bool)
    (B : OggCES.jointSignSubgroup (divisorOperator N) e) (n : ℕ) (pos : 0<n)
    (atInfinity : (n:ℤ) ∣ B.val.val.val (cuspInftyBar N)) :
    ∃ D : OggCES.jointSignSubgroup (divisorOperator N) e, n • D = B := by
  let V := B.val.val.val
  let property (v : Place C E) := (n:ℤ) ∣ V v
  have gen (p : exactPrimes N) (v : Place C E) : property (pointAction N p • v) ↔ property v := by
    have act := SemilinearAut.divisor_smul_apply_smul (pointAction N p) V v
    have sg := B.property p
    cases eqn : e p with
    | false =>
      have h : divisorOperator N p B.val = -B.val := by simpa [OggCES.signHom,eqn] using sg
      rw [show pointAction N p • V = -V from congrArg (fun a : A => a.val.val) h] at act
      change -(V (pointAction N p • v)) = V v at act
      change _ ∣ _ ↔ _ ∣ V v
      rw [← act,Int.dvd_neg]
    | true =>
      have h : divisorOperator N p B.val = B.val := by simpa [OggCES.signHom,eqn] using sg
      rw [show pointAction N p • V = V from congrArg (fun a : A => a.val.val) h] at act
      change _ ∣ _ ↔ _ ∣ V v
      rw [act]
  have invariant {g} (hg : g ∈ cuspActionGroup N) : ∀ v, property (g • v) ↔ property v := by
    induction hg using Subgroup.closure_induction with
    | mem g h => obtain ⟨p,rfl⟩ := h; exact gen p
    | one => simp
    | mul g h _ _ ih jh => intro v; rw [mul_smul,ih,jh]
    | inv g _ ih => intro v; simpa only [smul_inv_smul] using (ih (g⁻¹ • v)).symm
  have dv (v : Place C E) : (n:ℤ) ∣ V v := by
    by_cases reg : 0 ≤ v.ord (CharPModel.jBar N)
    · exact (B.val.property.1 v reg) ▸ dvd_zero _
    obtain ⟨g,hg,rfl⟩ := cusp_in_orbit_of_infty N level v (lt_of_not_ge reg)
    exact (invariant hg _).mpr atInfinity
  let W : Divisor C E := V.mapRange (· / (n:ℤ)) (Int.zero_ediv _)
  have mult : n • W = V := by
    ext v
    change (n:ℤ) * (V v / (n:ℤ)) = V v
    rw [mul_comm,Int.ediv_mul_cancel (dv v)]
  let D : Divisor.degZero (K:=C) (F:=↥E) := ⟨W,by
    have deg := congrArg Divisor.degree mult
    rw [map_nsmul,show Divisor.degree V = 0 from B.val.val.property,nsmul_eq_mul] at deg
    exact (mul_eq_zero.mp deg).resolve_left (Nat.cast_ne_zero.mpr pos.ne')⟩
  have cusp : D ∈ Cuspidal.geometricDivisors N := by
    intro v hv
    change V v / (n:ℤ) = 0
    rw [show V v = 0 from B.val.property.1 v hv,Int.zero_ediv]
  let Q : A := ⟨D,Cuspidal.geometricDivisors_eq_rationalDivisors_of_squarefree N level ▸ cusp⟩
  have recover : n • Q = B.val := Subtype.ext (Subtype.ext mult)
  have signs : Q ∈ OggCES.jointSignSubgroup (divisorOperator N) e := by
    intro p
    have s := B.property p
    rw [← recover,map_nsmul,map_nsmul] at s
    apply Subtype.ext
    apply Subtype.ext
    apply Finsupp.ext
    intro v
    have s' := congrArg (fun b : A => b.val.val v) s
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne' : (n:ℤ) ≠ 0) s'
  exact ⟨⟨Q,signs⟩,Subtype.ext recover⟩

end OggCES.J0.AtkinLehnerSigns

