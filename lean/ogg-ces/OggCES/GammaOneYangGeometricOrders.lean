import OggCES.GammaOneYangSplitParameter
import OggCES.GammaOneYangCuspNumerator
import OggCES.GammaOneTowerLeadingParameter
import OggCES.GammaOneCuspWidthFormula
import OggCES.GammaOneYangUnitPresentation

/-! # Yang's order formula on the actual geometric cusps of X₁(N) -/

noncomputable section
namespace OggCES.J1.Yang

open OggCES.J0 CongruenceFourier UpperHalfPlane ModularCurve OggCES.J1.Cuspidal OggCES.J1.GoodHecke
open Function
open scoped MatrixGroups

/-- The integer numerator of the Bernoulli sum for a cusp whose first
column has upper entry x and denominator d. -/
def cuspNumerator (N d : ℕ) (x : ℤ) (m : ℕ → ℤ) : ℤ :=
  ∑ i ∈ indices N, bernoulliNumerator d (((i:ℤ)*x)%(d:ℤ)).toNat * m i

private theorem product_split_parameter {N : ℕ} [NeZero N] (g : SL(2,ℤ)) (s : CuspSplit N g) (m : ℕ → ℤ) :
    let w := N*(12*N)*s.k
    let b := (s.a:ℤ)*(s.k:ℤ)^2*cuspNumerator N s.a (g 0 0) m
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧ ∀ z : ℍ,
      product N (NeZero.pos N) m (g • z) = (Periodic.qParam w z)^b * V (Periodic.qParam w z) := by
  classical
  let w := N*(12*N)*s.k
  let u (i : ℕ) := bernoulliNumerator s.a (((i:ℤ)*g 0 0)%(s.a:ℤ)).toNat
  let t (i : ℕ) := (s.a:ℤ)*(s.k:ℤ)^2*u i
  have each (i : ℕ) (hi : i ∈ indices N) : ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ z : ℍ, factor N (NeZero.pos N) i (g • z) = (Periodic.qParam w z)^t i * U (Periodic.qParam w z) := by
    have bounds := Finset.mem_Icc.mp (show i ∈ Finset.Icc 1 ((N-1)/2) from hi)
    obtain ⟨U,an,nz,val⟩ := factor_split_leading bounds.1 (by omega : i < N) g s
    refine ⟨U,an,nz,fun z ↦ ?_⟩
    simpa only [w,t,u,bernoulliNumerator_at_split,mul_assoc] using val z
  choose! U hA hU vals using each
  let V (q : ℂ) := ∏ i ∈ indices N, (U i q)^(m i)
  refine ⟨V,Finset.analyticAt_fun_prod _ (fun i hi ↦ (hA i hi).fun_zpow (hU i hi)),
    Finset.prod_ne_zero_iff.mpr (fun i hi ↦ zpow_ne_zero _ (hU i hi)),fun z ↦ ?_⟩
  let q := Periodic.qParam w z
  have nz : q ≠ 0 := Periodic.qParam_ne_zero _
  have expn : ∑ i ∈ indices N, t i*m i = (s.a:ℤ)*(s.k:ℤ)^2*cuspNumerator N s.a (g 0 0) m := by
    simp only [t,u,cuspNumerator,Finset.mul_sum,mul_assoc]
  change (∏ i ∈ indices N, factor N (NeZero.pos N) i (g • z)^m i) =
    q^((s.a:ℤ)*(s.k:ℤ)^2*cuspNumerator N s.a (g 0 0) m)*V q
  rw [← expn,Finset.prod_congr rfl (fun i hi ↦ congrArg (· ^ (m i)) (vals i hi z))]
  change (∏ i ∈ indices N, (q^t i*U i q)^m i) = _ * ∏ i ∈ indices N, (U i q)^m i
  simp only [mul_zpow,← zpow_mul,Finset.prod_mul_distrib,zpow_sum_eq_prod _ _ q nz]

/-- The scaled order at g∞ is the integral Bernoulli numerator of the manuscript,
for every admissible exponent vector, every odd level N ≥ 5 and every integral cusp. -/
theorem yang_order_at_fourier_cusp {N : ℕ} [NeZero N] (large : 5≤N) (odd : Odd N)
    (m : ℕ → ℤ) (hm : YangLattice N m) (g : SL(2,ℤ)) :
    let d := N.gcd (g 1 0).natAbs
    12*(d:ℤ)*(fourierCuspPlace N g).ord
      (rationalFunctionHom (x1FunctionField N) (rationalFunction N odd m hm).val) = cuspNumerator N d (g 0 0) m := by
  obtain ⟨s⟩ := split_nonempty N (NeZero.pos N) g
  let F := rationalFunctionHom (x1FunctionField N) (rationalFunction N odd m hm).val
  let i := generator N odd m hm
  have val : (OggCES.J1.GoodHecke.geometricEmbedding N F).val = i.value := by
    change (geometricEmbedding N (rationalFunctionHom _ (rationalFunction N odd m hm).val)).val = (generator N odd m hm).value
    rw [geometricEmbedding_rational,towerEmbedding_rationalFunction]
  have nf : F ≠ 0 := (map_ne_zero _).mpr (rationalFunction N odd m hm).ne_zero
  have ni : i.value ≠ 0 := fun z ↦ nf ((map_eq_zero (geometricEmbedding N)).mp (Subtype.ext (val.trans z)))
  obtain ⟨U,an,unit,terms⟩ := product_split_parameter g s m
  let B := cuspNumerator N s.a (g 0 0) m
  let w := N*(12*N)*s.k
  have wp : 0<w := Nat.mul_pos (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos (by decide) (NeZero.pos N))) s.kpos
  have ord := tower_order_of_leading_parameter i ni g wp ((s.a:ℤ)*(s.k:ℤ)^2*B) U an unit terms
  have qval : (cuspExpansion N g F).order = ((s.a:ℚ)*(s.k:ℚ)^2*(B:ℚ))/(w:ℚ) := by
    change (modularSlash g (geometricEmbedding N F).val).val.order = _
    rw [val,ord]
    push_cast
    rfl
  let v := fourierCuspPlace N g
  have e : -(v.ord (geometricJ N)) = (s.k:ℤ) := by
    have div : N/s.a = s.k := (congrArg (· / s.a) s.ak.symm).trans (Nat.mul_div_cancel_left _ s.apos)
    have eqn := fourierCusp_poleMultiplicity large g
    rw [← split_denominator s,div] at eqn
    exact (Int.toNat_of_nonneg (neg_nonneg.mpr (fourierCuspPlace_pole N g).le)).symm.trans (congrArg Nat.cast eqn)
  have factor : -((v.ord (geometricJ N) : ℤ) : ℚ) = (s.k:ℚ) := by exact_mod_cast e
  have h := fourierCuspPlace_order N g F nf
  change ((v.ord F : ℤ):ℚ) = -((v.ord (geometricJ N) : ℤ):ℚ)*(cuspExpansion N g F).order at h
  rw [factor,qval] at h
  have ak : (N:ℚ) = (s.a:ℚ)*s.k := by exact_mod_cast s.ak.symm
  have ap : (s.a:ℚ) ≠ 0 := by exact_mod_cast s.apos.ne'
  have kp : (s.k:ℚ) ≠ 0 := by exact_mod_cast s.kpos.ne'
  rw [← split_denominator s]
  change 12*(s.a:ℤ)*v.ord F = B
  have target : 12*(s.a:ℚ)*(v.ord F:ℚ) = (B:ℚ) := by
    rw [h]
    dsimp only [w]
    push_cast
    rw [ak]
    field_simp [ap,kp]
  exact_mod_cast target

end OggCES.J1.Yang

