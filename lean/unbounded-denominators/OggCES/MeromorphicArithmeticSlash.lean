module

public import OggCES.MeromorphicCuspEquations
public import OggCES.FiniteEquationDescent

/-! All SL₂(ℤ) translates of any arithmetic meromorphic congruence generator
have actual arithmetic Fourier representatives. The original function can have
arbitrary interior poles and arbitrary cusp pole order. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier

open Function Filter UpperHalfPlane ModularForm TraceCongruence LaurentEvaluation WeakOrbit
open scoped MatrixGroups Topology Polynomial

/-- The Laurent germ of a normalized Fourier representative has algebraic
coefficients even when its normalization scalar is zero. -/
theorem Represents.arithmetic_laurent {w : ℕ} {f : ℍ → ℂ} {x : Laurent} (rep : Represents w f x) :
    ∃ (Y : ℂ → ℂ) (u : LaurentSeries ℂ), MeromorphicAt Y 0 ∧
      (∀ z : ℍ, f z = Y (Periodic.qParam w z)) ∧
      (∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates u q (Y q)) ∧ ∀ n : ℤ, IsAlgebraic ℚ (u.coeff n) := by
  obtain ⟨Y,U,t,c,val,mU,_,values,alg,_⟩ := rep
  let S := PowerSeries.C c * taylorAtZero U
  refine ⟨Y,PadicDisc.pack t S,?_,val,?_,fun n ↦ ?_⟩
  · apply (MeromorphicAt.meromorphicAt_congr values).mpr
    exact ((analyticAt_id.meromorphicAt.zpow t).mul (MeromorphicAt.const c 0)).mul mU.meromorphicAt
  · filter_upwards [values,PadicDisc.taylor_eval mU,self_mem_nhdsWithin] with q e tU nq
    have su : HasSum (fun i : ℕ ↦ S.coeff i*q^i) (c*U q) := by
      simpa only [S,PowerSeries.coeff_C_mul,mul_assoc] using tU.mul_left c
    rw [e,mul_assoc]
    exact PadicDisc.pack_eval (show q ≠ 0 from nq) su
  · rw [PadicDisc.pack,HahnSeries.coeff_single_mul,one_mul]
    change IsAlgebraic ℚ ((S : LaurentSeries ℂ).coeff (n-t))
    rw [PowerSeries.coeff_coe]
    split_ifs
    · exact isAlgebraic_zero
    · simpa only [S,PowerSeries.coeff_C_mul] using alg (n-t).natAbs

/-- One descended equation works at all cusps. At every new cusp the
entire Laurent series belongs to a single finite extension of ℚ. -/
theorem all_cusp_number_fields {f : ℍ → ℂ} (sf : IsCongruenceMeromorphicFunction f)
    {w : ℕ} (hw : 0 < w) {x : Laurent} (rep : Represents w f x) :
    ∀ (g : SL(2,ℤ)) {v : ℕ}, 0 < v → ∀ B : ℂ → ℂ, MeromorphicAt B 0 →
      (∀ z : ℍ, f (g • z) = B (Periodic.qParam v z)) →
      ∃ (s : LaurentSeries ℂ) (E : IntermediateField ℚ ℂ),
        (∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates s q (B q)) ∧ FiniteDimensional ℚ E ∧ ∀ n, s.coeff n ∈ E := by
  obtain ⟨⟨m,hm,inv⟩,mer,cus⟩ := sf
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨P,nP,rel⟩ := AnalyticPoles.meromorphic_equation (Γ := CongruenceSubgroup.Gamma m) inv mer cus
  obtain ⟨Y,u,ym,yv,ev,alg⟩ := rep.arithmetic_laurent
  obtain ⟨E,dim,Q,nQ,qRel⟩ := descend_arithmetic_equation hw alg P nP (formal_of_pointwise hw yv ev P rel)
  let _ : FiniteDimensional ℚ E := dim
  intro g v hv B bm bv
  obtain ⟨t,A,am,fac⟩ := MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mp bm
  let s := PadicDisc.pack t (taylorAtZero A)
  have be : ∀ᶠ q in 𝓝[≠] (0:ℂ), Evaluates s q (B q) := by
    filter_upwards [self_mem_nhdsWithin,fac,PadicDisc.taylor_eval am] with q nq eqn ta
    simpa only [eqn,sub_zero,smul_eq_mul] using PadicDisc.pack_eval (b := t) (show q ≠ 0 from nq) ta
  obtain ⟨F,finite,all⟩ := common_field_of_equation hv s Q nQ
    (equation_at_slash mer hw ym yv ev _ qRel g hv bm bv be)
  exact ⟨s,F,be,finite,all⟩

/-- Every arithmetic generator of the full congruence Fourier tower has
actual arithmetic slash translates, including generators with interior poles. -/
theorem meromorphic_slash_representative {f : ℍ → ℂ} (sf : IsCongruenceMeromorphicFunction f)
    {w : ℕ} (hw : 0 < w) {x : Laurent} (rep : Represents w f x)
    (g : SL(2,ℤ)) {v : ℕ} (hv : 0 < v) (par : MeromorphicInParameter v (f ∣[(0:ℤ)] g)) :
    ∃ y : fieldAtWidth v, Represents v (f ∣[(0:ℤ)] g) y.val := by
  obtain ⟨B,bm,bval⟩ := par
  have bv (z : ℍ) : f (g • z) = B (Periodic.qParam v z) := by
    simpa only [SL_slash_apply,neg_zero,zpow_zero,mul_one] using bval z
  obtain ⟨s,E,ev,dim,mem⟩ := all_cusp_number_fields sf hw rep g hv B bm bv
  let _ := dim
  have alg (n : ℤ) : IsAlgebraic ℚ (s.coeff n) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨s.coeff n,mem n⟩ : E)).algHom E.val
  obtain ⟨y,rep'⟩ := represents_of_arithmetic_laurent hv ⟨B,bm,bval⟩ bval ev alg
  exact ⟨⟨y,Subfield.subset_closure ⟨_,congruence_slash sf g,rep'⟩⟩,rep'⟩

/-- An arbitrary generator, with no extra geometry or holomorphy, enters
the space carrying the genuine slash action of SL₂(ℤ). -/
theorem meromorphic_mem_arithmeticOrbit {f : ℍ → ℂ} (sf : IsCongruenceMeromorphicFunction f)
    {w : ℕ} (hw : 0 < w) {x : Laurent} (rep : Represents w f x) :
    ∃ F : ArithmeticOrbit, F.val = f := by
  refine ⟨⟨f,fun g ↦ ?_⟩,rfl⟩
  obtain ⟨v,hv,par⟩ := sf.2.2 g
  exact ⟨⟨v,hv⟩,meromorphic_slash_representative sf hw rep g hv par⟩

end OggCES.J0.CongruenceFourier
