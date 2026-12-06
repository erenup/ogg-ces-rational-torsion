import OggCES.GammaOnePrimeCuspParts
import OggCES.GammaOnePrimeCuspidalTorsion

/-! # Manin–Drinfeld for every geometric cusp divisor at prime level -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve OggCES.J1.HeckeRelation
variable {p : ℕ} [Fact p.Prime]
local notation "E" => x1FunctionFieldBar p
local notation "C" => AlgebraicClosure ℚ

/-- At every prime p≥5, an arbitrary degree-zero divisor supported on the
geometric cusps of X₁(p) represents a torsion point of its Jacobian. -/
theorem prime_geometric_cuspidal_torsion (large : 5 ≤ p) (D : GeometricDegreeZero p)
    (atOpen : ∀ v : GeometricPlace p, 0 ≤ v.ord (geometricJ p) → D.val v = 0) :
    IsOfFinAddOrder (Pic0.mk D) := by
  classical
  let R := rationalCuspPart D.val
  let Z := widthPrimeCycle p
  let m : ℤ := Z.degree
  have m_ne : m ≠ 0 := widthPrimeCycle_degree_ne_zero
  let B : GeometricDegreeZero p := ⟨m • R - R.degree • Z,by
    rw [Divisor.mem_degZero,map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm _ _)⟩
  have openB (v : GeometricPlace p) (hv : 0 ≤ v.ord (geometricJ p)) : B.val v = 0 := by
    have rv : R v = 0 := open_zero_of_infinity_support R (rationalCuspPart_support D.val) v hv
    have zv : Z v = 0 := widthPrimeCycle_open v hv
    change (m • R - R.degree • Z) v = 0
    rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,rv,zv,smul_zero,smul_zero,sub_self]
  let U : invariantPoleDivisors p := ⟨B,openB,by
    intro σ
    have fixedR := stable_of_infinity_support R (rationalCuspPart_support D.val) σ
    change _ • (m • R - R.degree • Z) = m • R - R.degree • Z
    rw [smul_sub,smul_comm _ m,smul_comm _ R.degree,fixedR,show _ • Z = Z from widthPrimeCycle_fixed σ]⟩
  let A := m • D - B
  have openA (v : GeometricPlace p) (hv : 0 ≤ v.ord (geometricJ p)) : A.val v = 0 := by
    change (m • D.val - B.val) v = 0
    rw [Finsupp.sub_apply,Finsupp.smul_apply,atOpen v hv,openB v hv,smul_zero,sub_self]
  have vanishes (d : (ZMod p)ˣ) : A.val (Diamond.pointAction p d • infinityPlace p) = 0 := by
    let v := Diamond.pointAction p d • infinityPlace p
    have rv : R v = D.val v := (rationalCuspPart_apply D.val v).trans (if_pos ⟨d,rfl⟩)
    have zv : Z v = 0 := widthPrimeCycle_rational d
    change (m • D.val - (m • R - R.degree • Z)) v = 0
    rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      rv,zv,smul_zero,sub_zero,sub_self]
  let W := SemilinearAut.ofAlgAut (primeFricke p)
  let T := SemilinearAut.degZeroSMulHom W A
  have support (v : GeometricPlace p) (hv : v ∈ T.val.support) : inInfinityOrbit p v := by
    have coeff := Finsupp.mem_support_iff.mp hv
    change (W • A.val) v ≠ 0 at coeff
    rw [SemilinearAut.divisor_smul_apply] at coeff
    have pole : (W⁻¹ • v).ord (geometricJ p) < 0 := by
      by_contra! reg
      exact coeff (openA _ reg)
    obtain ⟨i,h⟩ := (primeCuspOfLabel_bijective p large).2 ⟨W⁻¹ • v,pole⟩
    cases i with
    | inl a =>
      have e : primeRationalCusp p a = W⁻¹ • v := congrArg Subtype.val h
      exact (coeff (e ▸ vanishes _)).elim
    | inr a =>
      have e : W⁻¹ • primeRationalCusp p a = W⁻¹ • v := congrArg Subtype.val h
      exact ⟨_,(MulAction.injective W⁻¹ e).symm⟩
  let V : invariantPoleDivisors p := ⟨T,open_zero_of_infinity_support T.val support,
    stable_of_infinity_support T.val support⟩
  have torsionT : IsOfFinAddOrder (W • Pic0.mk A) := prime_invariant_cuspidal_torsion large V
  have torsionA := (DistribSMul.toAddMonoidHom (JOne p) W⁻¹).isOfFinAddOrder torsionT
  change IsOfFinAddOrder (W⁻¹ • W • Pic0.mk A) at torsionA
  rw [inv_smul_smul] at torsionA
  have rel : Pic0.mk A + Pic0.mk B = m • Pic0.mk D := by
    change (QuotientAddGroup.mk' _) (m • D - B) + (QuotientAddGroup.mk' _) B = _
    rw [map_sub,sub_add_cancel,map_zsmul]
    rfl
  have scaled := torsionA.add (prime_invariant_cuspidal_torsion large U)
  change IsOfFinAddOrder (Pic0.mk A + Pic0.mk B) at scaled
  rw [rel] at scaled
  obtain ⟨n,hn,kill⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp scaled
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n*m,mul_ne_zero hn m_ne,(mul_smul n m _).trans kill⟩

/-- In particular every rational point admitting a geometric cusp divisor
representative lies in the rational torsion subgroup. -/
theorem prime_geometricCuspidalClasses_le_torsion (large : 5 ≤ p) :
    geometricCuspidalClasses p ≤ AddCommGroup.torsion (rationalJOne p) := by
  rintro x ⟨D,hD,rep⟩
  have finite := prime_geometric_cuspidal_torsion large D hD
  obtain ⟨n,hn,kill⟩ := finite.exists_nsmul_eq_zero
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨n,hn,Subtype.ext ?_⟩
  change n • x.val = 0
  exact (congrArg (n • ·) rep.symm).trans kill

end OggCES.J1.Cuspidal

