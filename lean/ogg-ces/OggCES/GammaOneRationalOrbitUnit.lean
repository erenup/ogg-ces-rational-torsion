import OggCES.GammaOneRationalCuspDifferences
import OggCES.GammaOneRationalRepresentatives

/-! # Removing one Galois orbit from the support of a rational cusp divisor -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve
variable (N : ℕ) [NeZero N]

/-- If the nonrational cusps form a single orbit, a rational modular unit
of order one on that orbit removes it from every invariant cuspidal divisor.
This is the divisor argument in the proof of the paper's lemma on Cʳᵃᵗ(p). -/
theorem rationalClasses_eq_differences_of_orbit_unit
    (oneOrbit : ∀ v w : GeometricPlace N, v.ord (geometricJ N) < 0 → w.ord (geometricJ N) < 0 →
      (¬ ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v = v) →
      (¬ ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • w = w) →
        ∃ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v = w)
    (f : x1FunctionField N) (hf : f ≠ 0)
    (unit : ∀ v : GeometricPlace N, 0 ≤ v.ord (geometricJ N) →
      v.ord (rationalFunctionHom (x1FunctionField N) f) = 0)
    (orderOne : ∀ v : GeometricPlace N, v.ord (geometricJ N) < 0 →
      (¬ ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v = v) →
        v.ord (rationalFunctionHom (x1FunctionField N) f) = 1) :
    rationalCuspidalClasses N = rationalCuspDifferences N := by
  classical
  refine le_antisymm ?_ (differences_le_rational N)
  rintro x ⟨D,rfl⟩
  by_cases allFixed : ∀ v ∈ D.val.val.support, ∀ σ : GaloisGroup,
      arithmeticGalois (x1FunctionField N) σ • v = v
  · exact class_mem_differences_of_rational_support N D allFixed
  · push Not at allFixed
    obtain ⟨w,hw,τ,move⟩ := allFixed
    have pole {B : invariantPoleDivisors N} {v : GeometricPlace N} (mem : v ∈ B.val.val.support) :
        v.ord (geometricJ N) < 0 := by
      by_contra! reg
      exact Finsupp.mem_support_iff.mp mem (B.property.1 v reg)
    obtain ⟨B,cls,fixed,ord⟩ := exists_invariant_principal N hf
    let U : invariantPoleDivisors N := ⟨B,fun v hv ↦ (ord v).trans (unit v hv),fixed⟩
    have trivial : invariantClass N U = 0 := Subtype.ext cls
    let Z := D - D.val.val w • U
    have rat (v : GeometricPlace N) (hv : v ∈ Z.val.val.support) :
        ∀ σ : GaloisGroup, arithmeticGalois (x1FunctionField N) σ • v = v := by
      by_contra nonfixed
      obtain ⟨σ,e⟩ := oneOrbit w v (pole hw) (pole hv) (fun h ↦ move (h τ)) nonfixed
      have const : D.val.val v = D.val.val w := by
        have h := SemilinearAut.divisor_smul_apply_smul (arithmeticGalois (x1FunctionField N) σ) D.val.val w
        rwa [e,D.property.2 σ] at h
      apply Finsupp.mem_support_iff.mp hv
      change D.val.val v - (D.val.val w • B.val) v = 0
      rw [Finsupp.smul_apply,zsmul_eq_mul,ord v,orderOne v (pole hv) nonfixed,mul_one,Int.cast_id,const,sub_self]
    have h := class_mem_differences_of_rational_support N Z rat
    simpa only [Z,map_sub,map_zsmul,trivial,zsmul_zero,sub_zero] using h

end OggCES.J1.Cuspidal

