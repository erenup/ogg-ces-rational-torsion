module

public import OggCES.FinitePowerReduction
public import OggCES.FrobeniusPoints

/-! Reduction on the actual generic points of a proper group scheme over the p-adic integers. -/

@[expose] public section
noncomputable section

local prefix:max "↧" => CommRingCat.of

namespace OggCES.AffineGroupReduction

open CategoryTheory AlgebraicGeometry Scheme MonObj GrpObj
open scoped MonObj
open OggCES.J0.LargePrime

/-- Restriction on group-scheme points is a homomorphism. -/
def restrictPoints {S : Scheme} {U T : Over S} (s : U ⟶ T) (G : Grp (Over S)) :
    (T ⟶ G.X) →* (U ⟶ G.X) where
  toFun x := s ≫ x
  map_one' := MonObj.comp_one _
  map_mul' _ _ := MonObj.comp_mul ..

variable (p : ℕ) [Fact p.Prime]
local instance : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
variable (G : Grp (Over (Spec ↧ℤ_[p]))) [IsProper G.X.hom]

private theorem integral_structure : ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p])).hom = 𝟙 _ :=
  Spec.map_id _

/-- Properness identifies the p-adic and integral group of points. -/
theorem generic_bijective :
    Function.Bijective (restrictPoints (baseChangeArrow (D := ℚ_[p])) G) := by
  have extend (x : (Spec ↧ℚ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) :=
    proper_padic_extension G.X.hom x.left
      (show x.left ≫ G.X.hom = padicGeneric p from x.w)
  constructor
  · intro y z h
    let x := restrictPoints (baseChangeArrow (D := ℚ_[p])) G y
    apply Over.OverMorphism.ext
    apply (extend x).unique
    · exact ⟨rfl,y.w.trans (integral_structure p)⟩
    · exact ⟨(congrArg (fun w ↦ w.left) h).symm,z.w.trans (integral_structure p)⟩
  · intro x
    obtain ⟨z,⟨hz,hπ⟩,_⟩ := extend x
    let y : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X := Over.homMk z (hπ.trans (integral_structure p).symm)
    exact ⟨y,Over.OverMorphism.ext hz⟩

/-- The group isomorphism taking an integral section to its generic restriction. -/
def genericPointEquiv :
    ((Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) ≃* ((Spec ↧ℚ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) :=
  MulEquiv.ofBijective _ (generic_bijective p G)

/-- Specialization of an actual p-adic point by its unique proper extension. -/
def properReduction :
    ((Spec ↧ℚ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) →* ((Spec ↧(ZMod p)).asOver (Spec ↧ℤ_[p]) ⟶ G.X) :=
  (restrictPoints (baseChangeArrow (D := ZMod p)) G).comp (genericPointEquiv p G).symm.toMonoidHom

@[simp] theorem properReduction_integral (x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X) :
    properReduction p G (baseChangeArrow (D := ℚ_[p]) ≫ x) = baseChangeArrow (D := ZMod p) ≫ x := by
  change restrictPoints _ G ((genericPointEquiv p G).symm (genericPointEquiv p G x)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Transfer injectivity from integral sections to generic points via the valuative criterion. -/
theorem properReduction_injOn_of_integral (n : ℕ)
    (hinj : Set.InjOn (fun x : (Spec ↧ℤ_[p]).asOver (Spec ↧ℤ_[p]) ⟶ G.X ↦
      baseChangeArrow (D := ZMod p) ≫ x) {x | x^n = 1}) :
    Set.InjOn (properReduction p G) {x | x^n = 1} := by
  intro x hx y hy he
  let e := (genericPointEquiv p G).symm
  apply e.injective
  apply hinj
  · change (e x)^n = 1
    rw [← map_pow,show x^n = 1 from hx,map_one]
  · change (e y)^n = 1
    rw [← map_pow,show y^n = 1 from hy,map_one]
  · exact he

/-- If multiplication by n is finite, reduction of p-adic n-torsion is injective at odd p,
including p-primary torsion. -/
theorem properReduction_injOn [IsCommMonObj G.X] (hp : 2 < p) (n : ℕ) (hn : 0 < n)
    [IsFinite (powerMap G n).hom.hom.left] :
    Set.InjOn (properReduction p G) {x | x^n = 1} :=
  properReduction_injOn_of_integral p G n (padic_odd_injOn_of_finite_power p G hp n hn)

end OggCES.AffineGroupReduction
