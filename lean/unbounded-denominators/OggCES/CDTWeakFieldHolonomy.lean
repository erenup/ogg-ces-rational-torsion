module
public import OggCES.CDTWeakFieldClearing

/-! Arithmetic holonomy bounds the entire weak modular field once the
cleared integral functions extend to the outer disc. The parameter
identification, rational coefficient denominator and Laurent pole removal are
carried out on the actual field. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CongruenceFourier CDTLambdaCoordinate PowerSeries

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

@[instance_reducible] def parameterAlgebra : Algebra (RatFunc ℚ) PuiseuxAmbient :=
  (base.subtype.comp parameterEquiv.toRingHom).toAlgebra
attribute [local instance] parameterAlgebra

/-- The analytic input for individual weak functions. An extra parameter
power permits cancellation at other cusps above lambda=0. -/
def ContinuationAt {N : ℕ} (hn : 0 < N) (u : PowerSeries ℂ) (r : ℝ) : Prop :=
  ∀ x ∈ boundedGenerators (2*N), ∀ (d : ℕ+) (k : ℕ) (A : PowerSeries ℤ),
    seriesEmbedding (Nat.mul_pos (by decide : 0 < 2) hn) A = (d:ℕ)*coordinateValue^k*x →
    ∃ (t : ℕ) (B T : ℝ), 1 ≤ B ∧ 1 ≤ T ∧
      Nonempty (TwoDiscs ((expand N hn.ne' forward)^t*A) u r B T)

theorem weak_field_degree {N : ℕ} (hn : 0 < N) {u : PowerSeries ℂ} {r Q : ℝ}
    (par : TwoDiscs (expand N hn.ne' forward) u r 1 Q) (hr : 0 < r) (r1 : r ≤ 1) (hQ : 1 ≤ Q)
    (level : 2 ≤ N) (derivative : (1-((N:ℝ)⁻¹)^3/4)*normalizedGammaFactor N ≤ ‖u.constantCoeff‖)
    (continuation : ContinuationAt hn u r) :
    FiniteDimensional base (R N) ∧ (Module.finrank base (R N) : ℝ) ≤ 108*(N:ℝ)^3*logarithmicMean par.outer := by
  let e := seriesEmbedding (Nat.mul_pos (by decide : 0 < 2) hn)
  let p := expand N hn.ne' forward
  have param : e p = algebraMap (RatFunc ℚ) PuiseuxAmbient RatFunc.X := (coordinate_at_width hn).trans parameter_X.symm
  let H := IntermediateField.adjoin (RatFunc ℚ) (admissible e u r)
  have expand : 1 < ‖u.constantCoeff‖ := by
    have np : (0:ℝ)<N := by exact_mod_cast hn
    have gain : 0 < ((N:ℝ)⁻¹)^3/8 := by positivity
    linarith [(gamma_factor_after_shrinking level).trans derivative]
  let : FiniteDimensional (RatFunc ℚ) H := integral_field_finite e p param par hr r1 hQ expand
  have ic : base ≤ H.toSubfield := by
    intro y hy
    obtain ⟨b,hb⟩ := parameterEquiv.surjective (⟨y,hy⟩ : base)
    have eb : algebraMap (RatFunc ℚ) PuiseuxAmbient b = y := congrArg Subtype.val hb
    rw [← eb]
    exact H.algebraMap_mem b
  let E := Subfield.extendScalars ic
  let idE : H ≃+* E := RingEquiv.refl _
  have comm : (algebraMap base E).comp parameterEquiv.toRingHom = idE.toRingHom.comp (algebraMap (RatFunc ℚ) H) := rfl
  let : Module.Finite base E := Module.Finite.of_equiv_equiv parameterEquiv idE comm
  have same := Algebra.finrank_eq_of_equiv_equiv parameterEquiv idE comm
  have nc : coordinateValue ≠ 0 := by
    rw [← parameter_X]
    change (base.subtype (parameterEquiv RatFunc.X)) ≠ 0
    exact (map_ne_zero base.subtype).2 ((map_ne_zero parameterEquiv).2 RatFunc.X_ne_zero)
  have incl : R N ≤ E := by
    rw [R,ite_eq_right hn.ne']
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨d,k,A,eqn⟩ := integral_after_coordinate_power hn hx
    obtain ⟨t,B,T,lb,lt,ext⟩ := continuation x hx d k A eqn
    have mem : e (p^t*A) ∈ H := IntermediateField.subset_adjoin _ _ ⟨_,B,T,lb,lt,ext,rfl⟩
    rw [map_mul,map_pow,show e p=coordinateValue from coordinate_at_width hn,eqn] at mem
    let s : PuiseuxAmbient := coordinateValue^t * ((d:ℕ)*coordinateValue^k)
    have cs : coordinateValue ∈ H := (coordinate_at_width hn) ▸ (param.symm ▸ H.algebraMap_mem RatFunc.X)
    have di : ((d:ℕ) : PuiseuxAmbient) ∈ H := H.natCast_mem (d:ℕ)
    have hs : s ∈ H := H.mul_mem (H.pow_mem cs t) (H.mul_mem di (H.pow_mem cs k))
    have dn : ((d:ℕ) : PuiseuxAmbient) ≠ 0 := Nat.cast_ne_zero.mpr d.property.ne'
    have nz : s ≠ 0 := mul_ne_zero (pow_ne_zero _ nc) (mul_ne_zero dn (pow_ne_zero _ nc))
    have sx : s*x ∈ H := by simpa only [s,mul_assoc] using mem
    change x ∈ H
    simpa only [mul_div_cancel_left₀ _ nz] using H.div_mem sx hs
  let ι := IntermediateField.inclusion incl
  refine ⟨Module.Finite.of_injective ι.toLinearMap ι.injective,?_⟩
  have le := LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) ι.injective
  rw [← same] at le
  exact (show (Module.finrank base (R N) : ℝ) ≤ Module.finrank (RatFunc ℚ) H by exact_mod_cast le).trans
    (holonomy_field_degree e p param par hr r1 hQ level derivative)
end OggCES.CDT.WeakFields
