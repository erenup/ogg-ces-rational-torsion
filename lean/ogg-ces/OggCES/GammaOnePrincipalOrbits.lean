import OggCES.GammaOneRationalRepresentatives
import Definitions.Def_ModularCurve_LaurentDescent
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! # Rational and geometric principal divisors at an invariant integer-valued functional -/

noncomputable section
namespace OggCES.J1.Cuspidal

open AlgebraicCurve ModularCurve

local notation "C" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N]
local notation "F" => x1FunctionField N
local notation "E" => x1FunctionFieldBar N

omit [NeZero N] in
/-- A geometric modular function has only finitely many conjugates over ℚ. -/
theorem finite_geometric_function_orbit (x : E) :
    (Set.range fun σ : GaloisGroup ↦ arithmeticGalois F σ • x).Finite := by
  classical
  let P (z : LaurentSeries C) := (Set.range fun σ : GaloisGroup ↦ coeffMap σ.toRingHom z).Finite
  have unary {x : LaurentSeries C} (hx : P x) (u : LaurentSeries C → LaurentSeries C) :
      (Set.range fun σ : GaloisGroup ↦ u (coeffMap σ.toRingHom x)).Finite :=
    (hx.image u).subset (by rintro _ ⟨σ,rfl⟩; exact ⟨_,⟨σ,rfl⟩,rfl⟩)
  have binary {x y : LaurentSeries C} (hx : P x) (hy : P y) (b : LaurentSeries C → LaurentSeries C → LaurentSeries C) :
      (Set.range fun σ : GaloisGroup ↦ b (coeffMap σ.toRingHom x) (coeffMap σ.toRingHom y)).Finite :=
    ((hx.prod hy).image (fun p ↦ b p.1 p.2)).subset (by
      rintro _ ⟨σ,rfl⟩
      exact ⟨(coeffMap σ.toRingHom x,coeffMap σ.toRingHom y),⟨⟨σ,rfl⟩,⟨σ,rfl⟩⟩,rfl⟩)
  have mem := x.property
  rw [mem_laurentBaseChange_iff] at mem
  have fp : P x.val := by
    apply Subfield.closure_induction (p := fun z _ ↦ P z) _ _ _ _ _ _ mem
    · rintro y (⟨a,rfl⟩ | ⟨q,_,rfl⟩)
      · have roots := (minpoly ℚ a).rootSet_finite C
        refine (roots.image (algebraMap C (LaurentSeries C))).subset ?_
        rintro _ ⟨σ,rfl⟩
        refine ⟨σ a,(isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral a)).mp
          (isConjRoot_of_algEquiv a σ),?_⟩
        exact (coeffMap_algebraMap_apply σ.toRingHom a).symm
      · simp only [P,coeffMap_coeffEmb_apply]
        exact Set.finite_singleton _ |>.subset (by rintro _ ⟨_,rfl⟩; rfl)
    · simp [P]
    · intro a b _ _ ha hb
      simpa only [P,map_add] using binary ha hb (· + ·)
    · intro a _ ha
      simpa only [P,map_neg] using unary ha Neg.neg
    · intro a _ ha
      simpa only [P,map_inv₀] using unary ha Inv.inv
    · intro a b _ _ ha hb
      simpa only [P,map_mul] using binary ha hb (· * ·)
  have fval : (Set.range fun σ : GaloisGroup ↦ ((arithmeticGalois F σ • x : E) : LaurentSeries C)).Finite := fp
  rw [Set.range_comp' Subtype.val] at fval
  exact fval.of_finite_image Subtype.val_injective.injOn

private local instance orbitCurve : IsCurveOver C ↥E := isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 C N

/-- Averaging a geometric principal divisor over its Galois orbit reduces any
Galois-invariant integral linear functional to principal divisors defined over ℚ. -/
theorem zero_on_geometric_principal (L : Divisor C E →+ ℤ)
    (invariant : ∀ (σ : GaloisGroup) D, L (arithmeticGalois F σ • D) = L D)
    (rational : ∀ (f : F) (_ : f ≠ 0) (D : Divisor C E),
      (∀ v : GeometricPlace N, D v = v.ord (rationalFunctionHom F f)) → L D = 0)
    {D : Divisor C E} (principal : D.IsPrincipal) : L D = 0 := by
  classical
  obtain ⟨x,hx,ord⟩ := principal
  let div (a : E) : Divisor C E := if ha : a=0 then 0 else (HasPrincipalDivisors.exists_divisor (K := C) a ha).choose
  have applyDiv (a : E) (ha : a ≠ 0) (v : GeometricPlace N) : div a v = v.ord a := by
    unfold div
    rw [dif_neg ha]
    exact (HasPrincipalDivisors.exists_divisor (K := C) a ha).choose_spec.1 v
  have image (σ : GaloisGroup) : div (arithmeticGalois F σ • x) = arithmeticGalois F σ • D := by
    let s := arithmeticGalois F σ
    have nz : s • x ≠ 0 := (map_ne_zero (SemilinearAut.toRingAut s)).mpr hx
    ext v
    rw [applyDiv _ nz,SemilinearAut.divisor_smul_apply,ord]
    have h := SemilinearAut.ord_smul s (s⁻¹ • v) x
    rwa [smul_inv_smul] at h
  let : DistribMulAction GaloisGroup (Divisor C E) := DistribMulAction.compHom _ (arithmeticGalois F)
  let O := MulAction.orbit GaloisGroup D
  have fin : O.Finite := ((finite_geometric_function_orbit N x).image div).subset (by
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ,rfl⟩,image σ⟩)
  let := fin.fintype
  let : Nonempty O := ⟨⟨D,MulAction.mem_orbit_self D⟩⟩
  let B := ∑ v : O, (v:Divisor C E)
  have pr : B.IsPrincipal := by
    change B ∈ (Divisor.principal : AddSubgroup (Divisor C E))
    apply AddSubgroup.sum_mem
    intro v _
    obtain ⟨σ,eqn⟩ := v.property
    exact eqn ▸ SemilinearAut.smul_mem_principal (arithmeticGalois F σ) ⟨x,hx,ord⟩
  have fixed (σ : GaloisGroup) : arithmeticGalois F σ • B = B := by
    change σ • (∑ v : O, (v:Divisor C E)) = _
    rw [Finset.smul_sum]
    exact Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm O) (fun v : O ↦ (v:Divisor C E))
  obtain ⟨f,hf,ordB⟩ := exists_rational_generator N B pr fixed
  have val (v : O) : L (v:Divisor C E) = L D := by
    obtain ⟨σ,e⟩ := v.property
    exact e ▸ invariant σ D
  have z := rational f hf B ordB
  change L (∑ v : O, (v:Divisor C E)) = 0 at z
  rw [map_sum] at z
  simp only [val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end OggCES.J1.Cuspidal

