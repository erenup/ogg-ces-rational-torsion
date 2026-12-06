import OggCES.GammaOneAffineFactorization

/-! # Dividing compact principal divisors and descending their constants on X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]
local notation "C" => AlgebraicClosure ℚ
local notation "F" => x1FunctionField N
local notation "E" => x1FunctionFieldBar N
local notation "ι" => rationalFunctionHom F

private local instance kummerCurve : IsCurveOver C ↥E := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C N
private local instance kummerFiniteType : Algebra.EssFiniteType C ↥E := essFiniteType_x1FunctionFieldBar N

/-- On the rational curve two functions with the same order at every geometric
place have a *rational* proportionality constant. -/
theorem equal_orders_rational_ratio (f g : Fˣ)
    (orders : ∀ v : GeometricPlace N, v.ord (ι f.val) = v.ord (ι g.val)) :
    ∃ c : ℚˣ, f = Units.map (algebraMap ℚ F).toMonoidHom c * g := by
  obtain ⟨c,_,prop⟩ := RationalCurveDivisors.equal_orders_constant_ratio F
    ((map_ne_zero ι).mpr f.ne_zero) ((map_ne_zero ι).mpr g.ne_zero) orders
  let x : F := f.val/g.val
  have constant : ι x = algebraMap C E c := by
    change ι (f.val/g.val) = _
    rw [map_div₀,prop,mul_div_cancel_right₀ _ ((map_ne_zero ι).mpr g.ne_zero)]
  let a := (x.val : LaurentSeries ℚ).coeff 0
  have coeff := congrArg (fun z : E ↦ (z.val : LaurentSeries C).coeff 0) constant
  change (coeffEmb C x.val).coeff 0 = (algebraMap C (LaurentSeries C) c).coeff 0 at coeff
  rw [algebraMap_laurentSeries_eq_single,HahnSeries.coeff_single_same] at coeff
  have ac : (a : C) = c := coeff
  have xa : x = (algebraMap ℚ F) a := by
    apply (rationalFunctionHom F).injective
    rw [constant,← ac]
    simp only [eq_ratCast,map_ratCast]
  have an : a ≠ 0 := by
    intro h
    exact (div_ne_zero f.ne_zero g.ne_zero) (xa.trans (h ▸ map_zero _))
  refine ⟨Units.mk0 a an,Units.ext ?_⟩
  exact (div_eq_iff g.ne_zero).mp xa

/-- The complete divisor of f divided by n is rational, has degree zero, and
its Jacobian class is killed by n. This version includes the cusp orders. -/
theorem divide_compact_divisor (n : ℕ) (pos : 0<n) (f : Fˣ)
    (orders : ∀ v : GeometricPlace N, (n:ℤ) ∣ v.ord (ι f.val)) :
    ∃ D : GeometricDegreeZero N, (∀ σ : GaloisGroup, arithmeticGalois F σ • D.val = D.val) ∧
      n • Pic0.mk D = 0 ∧ ∀ v, (n:ℤ) * D.val v = v.ord (ι f.val) := by
  obtain ⟨B,cls,fixed,ord⟩ := exists_invariant_principal N f.ne_zero
  let D : Divisor C E := B.val.mapRange (· / (n:ℤ)) (Int.zero_ediv _)
  have mult (v : GeometricPlace N) : (n:ℤ) * D v = B.val v := by
    change (n:ℤ) * (B.val v / (n:ℤ)) = B.val v
    rw [mul_comm,Int.ediv_mul_cancel ((ord v).symm ▸ orders v)]
  have recover : n • D = B.val := by
    ext v
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using mult v
  have nz : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  let A : GeometricDegreeZero N := ⟨D,by
    have degree := congrArg Divisor.degree recover
    rw [map_nsmul,Divisor.mem_degZero.mp B.property,nsmul_eq_mul] at degree
    exact (mul_eq_zero.mp degree).resolve_left nz⟩
  have eqn : n • A = B := Subtype.ext recover
  refine ⟨A,fun σ ↦ ?_,?_,fun v ↦ (mult v).trans (ord v)⟩
  · ext v
    rw [SemilinearAut.divisor_smul_apply]
    change B.val (_ • v) / (n:ℤ) = B.val v / (n:ℤ)
    rw [← SemilinearAut.divisor_smul_apply,fixed σ]
  · change n • ((QuotientAddGroup.mk' _) A) = 0
    rw [← map_nsmul,eqn]
    exact cls

/-- A rational compact divisor whose n-fold multiple is the divisor of f is
fixed by Galois, so a principal such divisor gives a rational n-th root up to scalar. -/
theorem scalar_power_of_principal_divisor {n : ℕ} (pos : 0<n) (f : Fˣ) (D : GeometricDegreeZero N)
    (principal : Pic0.mk D = 0) (orders : ∀ v, (n:ℤ) * D.val v = v.ord (ι f.val)) :
    ∃ c : ℚˣ, ∃ h : Fˣ, f = Units.map (algebraMap ℚ F).toMonoidHom c * h^n := by
  obtain ⟨B,_,inv,ord⟩ := exists_invariant_principal N f.ne_zero
  have recover : n • D.val = B.val := by
    ext v
    rw [Finsupp.smul_apply,nsmul_eq_mul,orders,ord]
  have fixed (σ : GaloisGroup) : arithmeticGalois F σ • D.val = D.val := by
    have h := inv σ
    rw [← recover,smul_comm] at h
    ext v
    have e := DFunLike.congr_fun h v
    simp only [Finsupp.smul_apply,nsmul_eq_mul] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') e
  obtain ⟨h,hn,oh⟩ := exists_rational_generator N D.val ((QuotientAddGroup.eq_zero_iff _).mp principal) fixed
  let u := Units.mk0 h hn
  have same (v : GeometricPlace N) : v.ord (ι f.val) = v.ord (ι (u^n).val) := by
    rw [← orders v,oh v,Units.val_pow_eq_pow_val,map_pow]
    change (n:ℤ) * v.ord (ι h) = v.ord ((ι h)^n)
    simpa only [zpow_natCast] using (v.ord_zpow (ι h) (n:ℤ)).symm
  obtain ⟨c,hc⟩ := equal_orders_rational_ratio N f (u^n) same
  exact ⟨c,u,hc⟩

end OggCES.J1.Cuspidal

