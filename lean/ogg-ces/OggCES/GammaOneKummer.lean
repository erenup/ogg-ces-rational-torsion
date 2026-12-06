import OggCES.GammaOneRationalRepresentatives
import OggCES.DivisorCriterion

/-! # The Kummer divisor criterion on the arithmetic X₁(N) -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]
local notation "F₀" => x1FunctionField N
local notation "ι" => rationalFunctionHom F₀

/-- A rational modular unit has neither a zero nor a pole away from the cusps. -/
def AffineUnitFactorization (n : ℕ) : Prop :=
  ∀ f : F₀, f ≠ 0 →
    (∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → (n : ℤ) ∣ v.ord (ι f)) →
      ∃ u h : F₀, u ≠ 0 ∧ h ≠ 0 ∧ f = u * h ^ n ∧
        ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) → v.ord (ι u) = 0

/-- A fixed representative is cuspidal in the rational Jacobian exactly when its
orders off the cusps coincide with those of a rational function. -/
theorem mem_rationalCuspidalClasses_iff (x : rationalJOne N) (D : GeometricDegreeZero N)
    (fixed : ∀ σ : GaloisGroup, arithmeticGalois F₀ σ • D.val = D.val)
    (rep : Pic0.mk D = x.val) :
    x ∈ rationalCuspidalClasses N ↔ ∃ f : F₀, f ≠ 0 ∧ ∀ v : GeometricPlace N,
      0 ≤ v.ord (geometricJ N) → D.val v = v.ord (ι f) := by
  constructor
  · rintro ⟨B,hB⟩
    have e : Pic0.mk D = Pic0.mk B.val := rep.trans (congrArg Subtype.val hB.symm)
    obtain ⟨f,hf,orders⟩ := exists_rational_generator N _ (RationalCurveDivisors.class_eq_iff.mp e)
      (fun σ ↦ by rw [smul_sub,fixed σ,B.property.2 σ])
    refine ⟨f,hf,fun v hv ↦ ?_⟩
    simpa only [Finsupp.sub_apply,B.property.1 v hv,sub_zero] using orders v
  · rintro ⟨f,hf,orders⟩
    obtain ⟨B,hB,inv,ord⟩ := exists_invariant_principal N hf
    have cusp : D - B ∈ J0.UpstreamModular.poleDivisors (k := AlgebraicClosure ℚ) (geometricJ N) := by
      intro v hv
      change D.val v - B.val v = 0
      rw [orders v hv,ord,sub_self]
    have inv' (σ : GaloisGroup) : arithmeticGalois F₀ σ • (D.val-B.val) = D.val-B.val := by
      rw [smul_sub,fixed σ,inv σ]
    refine ⟨⟨D-B,cusp,inv'⟩,Subtype.ext ?_⟩
    change (QuotientAddGroup.mk' _) (D-B) = x.val
    rw [map_sub,show (QuotientAddGroup.mk' _) B = 0 from hB,sub_zero]
    exact rep

/-- The factorization in Theorem C implies saturation of rational cuspidal
classes at the same exponent on this very curve. -/
theorem cuspidal_saturated_of_affine_factorization {n : ℕ} (hn : 0 < n)
    (factor : AffineUnitFactorization N n) : SaturatedAt (rationalCuspidalClasses N) n := by
  intro x multiple
  obtain ⟨D,rep,fixed⟩ := exists_invariant_divisor N x
  have rep' : Pic0.mk (n • D) = (n • x).val := by
    change (QuotientAddGroup.mk' _) (n • D) = n • x.val
    rw [map_nsmul,show (QuotientAddGroup.mk' _) D = x.val from rep]
  obtain ⟨f,hf,hdiv⟩ := (mem_rationalCuspidalClasses_iff N (n • x) (n • D)
    (fun σ ↦ by change _ • (n • D.val) = n • D.val; rw [smul_comm,fixed σ]) rep').mp multiple
  have eq (v : GeometricPlace N) (hv : 0 ≤ v.ord (geometricJ N)) :
      v.ord (ι f) = (n : ℤ) * D.val v := by
    have h := (hdiv v hv).symm
    change v.ord (ι f) = (n • D.val) v at h
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using h
  obtain ⟨u,g,hu,hg,hfg,unit⟩ := factor f hf (fun v hv ↦ ⟨D.val v,eq v hv⟩)
  apply (mem_rationalCuspidalClasses_iff N x D fixed rep).mpr
  refine ⟨g,hg,fun v hv ↦ ?_⟩
  have pow_ord : v.ord ((ι g) ^ n) = (n : ℤ) * v.ord (ι g) := by
    simpa only [zpow_natCast] using v.ord_zpow (ι g) (n : ℤ)
  have h := (eq v hv).symm
  rw [hfg,map_mul,map_pow,v.ord_mul ((map_ne_zero _).mpr hu) (pow_ne_zero _ ((map_ne_zero _).mpr hg)),
    unit v hv,zero_add,pow_ord] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

/-- The same-level, same-prime deduction of Theorem B′ from the Γ₁ unit
factorization on the arithmetic modular function field. -/
theorem theoremBPrime_of_affine_factorization {ℓ : ℕ} (hℓ : 0 < ℓ)
    (factor : AffineUnitFactorization N ℓ) :
    let P := AddCommGroup.primaryComponent (rationalJOne N) ℓ
    AddCommGroup.torsion (rationalJOne N) ⊓ P = rationalCuspidalClasses N ⊓ P := by
  have tors : AddCommGroup.primaryComponent (rationalJOne N) ℓ ≤ AddCommGroup.torsion (rationalJOne N) := by
    rintro x ⟨k,hk⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨ℓ^k,pow_pos hℓ k,hk⟩
  exact (inf_eq_right.mpr tors).trans (inf_eq_right.mpr
    (cuspidal_saturated_of_affine_factorization N hℓ factor).primary_le).symm

end OggCES.J1.Cuspidal

