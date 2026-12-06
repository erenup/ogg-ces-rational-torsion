module
public import OggCES.CDTKummerIntermediateFields
public import OggCES.CDTKummerPrincipalActions

/-! Degree doubling for the bounded subfields with elementary abelian
monodromy attached to one Kummer radical. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups
set_option maxHeartbeats 2200000

private theorem relative_product {A B : IntermediateField base PuiseuxAmbient} (h : A ≤ B) :
    Module.finrank base A * Module.finrank A (IntermediateField.extendScalars h) = Module.finrank base B :=
  Module.finrank_mul_finrank base A (IntermediateField.extendScalars h)

theorem bounded_subfield_degree_double {n k : ℕ} (hn : 0<n) (hk : 0<k)
    [FiniteDimensional base (R (n*k))] {U V : IntermediateField base PuiseuxAmbient}
    (mU : M n ≤ U) (uR : U ≤ R n) (uV : U ≤ V) (mV : M (n*k) ≤ V) (vR : V ≤ R (n*k))
    {x : PuiseuxAmbient} (mem : x∈V) (new : x ∉ U ⊔ M (n*k)) :
    2*(Module.finrank base U/Module.finrank base (M n)) ≤
      Module.finrank base V/Module.finrank base (M (n*k)) := by
  have mn : M n ≤ M (n*k) := M_mono hn (Nat.mul_pos hn hk) (dvd_mul_right _ _)
  let A := IntermediateField.extendScalars mU
  let B := principalOverPrincipal hn hk
  let C := IntermediateField.extendScalars (mU.trans uV)
  have fin (K : IntermediateField base PuiseuxAmbient) (subK : K ≤ R (n*k)) :
      FiniteDimensional base K := by
    let f := IntermediateField.inclusion subK
    exact FiniteDimensional.of_injective f.toLinearMap f.injective
  have _ := fin _ (mU.trans (uV.trans vR))
  have _ : FiniteDimensional base B := fin _ (mV.trans vR)
  have _ : FiniteDimensional base C := fin _ vR
  have _ : FiniteDimensional (M n) B := FiniteDimensional.right base (M n) B
  have _ : FiniteDimensional (M n) C := FiniteDimensional.right base (M n) C
  have incl : A ⊔ B ≤ C := sup_le (show A ≤ C from uV) (show B ≤ C from mV)
  have outside : x ∉ A ⊔ B := by
    change x ∉ IntermediateField.extendScalars mU ⊔ IntermediateField.extendScalars mn
    rw [IntermediateField.extendScalars_sup]
    exact new
  have ld : A.LinearDisjoint B :=
    (weak_principal_linearDisjoint hn hk).of_le_left (show A ≤ weakOverPrincipal n from uR)
  have low := degree_double_of_new_element A B C incl ld (show x ∈ C from mem) outside
  have fR : Module.finrank base (M n)*Module.finrank (M n) A = Module.finrank base U :=
    relative_product mU
  have fB : Module.finrank base (M n)*Module.finrank (M n) B = Module.finrank base (M (n*k)) :=
    relative_product mn
  have fC : Module.finrank base (M n)*Module.finrank (M n) C = Module.finrank base V :=
    relative_product (mU.trans uV)
  have pos : 0<Module.finrank base (M n) := Module.finrank_pos
  rw [← fR,← fC,← fB,Nat.mul_div_cancel_left _ pos,Nat.mul_div_mul_left _ _ pos]
  exact (Nat.le_div_iff_mul_le (show 0<Module.finrank (M n) B from Module.finrank_pos)).mpr
    (by simpa only [Nat.mul_assoc] using low)

def BoundedForm.weaken {n m : ℕ} (a : BoundedForm n) (dvd : n∣m) : BoundedForm m :=
  { a with width := a.width.trans dvd, divides := a.divides.trans dvd }

namespace KummerKernel
variable {m n ℓ p : ℕ}

def relativeDegree (hn : 0<n) (K : KummerKernel (2*n) ℓ) : ℕ :=
  Module.finrank base (K.fixedField hn)/Module.finrank base (M n)

theorem relativeDegree_pos (hn : 0<n) (K : KummerKernel (2*n) ℓ)
    [FiniteDimensional base (R n)] : 0<K.relativeDegree hn := by
  have fin (U : IntermediateField base PuiseuxAmbient) (incl : U ≤ R n) :
      FiniteDimensional base U := FiniteDimensional.of_injective
    (IntermediateField.inclusion incl).toLinearMap (IntermediateField.inclusion incl).injective
  have _ := fin _ (principal_le_weak n)
  have _ := fin _ (K.fixedField_le_weak hn)
  let f := IntermediateField.inclusion (K.principal_le_fixedField hn)
  exact Nat.div_pos (LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective) Module.finrank_pos

theorem double_of_actions {n₀ : ℕ} (h₀ : 0<n₀) (hn : 0<n) (hp : 0<p)
    [FiniteDimensional base (R (n*p))] (a : BoundedForm (2*n₀)) (dvd : n₀∣n)
    (actions : PrincipalActions (2*n₀) ℓ a.f) (exc : a.f ∉ congruence 0)
    (K : KummerKernel (2*n) ℓ) (fix : K.group ≤ stabilizer a.f) (indep : K.EdgeLift p) :
    ∃ D : KummerKernel (2*(n*p)) ℓ, D.group ≤ K.group ∧
      2*K.relativeDegree hn ≤ D.relativeDegree (Nat.mul_pos hn hp) := by
  let b := a.dilate hp
  have dvd' : (2*n₀)*p ∣ 2*(n*p) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ dvd) _
  let c := b.weaken dvd'
  have invc : PrincipalActions (2*(n*p)) ℓ c.f := (actions.dilate hp).weaken dvd'
  have size := Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hn hp)
  let H := c.kernelOfActions size invc
  have levels : 2*n∣2*(n*p) := Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  let D := K.intersectAt H levels
  have fixb : D.group ≤ stabilizer b.f := (show D.group ≤ H.group from inf_le_right).trans
    (c.kernelOfActions_fixes size invc)
  have old := K.fixedField_mono hn (Nat.mul_pos hn hp) D (dvd_mul_right _ _) (show D.group≤K.group from inf_le_left)
  have new : b.value ∈ D.fixedField (Nat.mul_pos hn hp) := by
    change b.value ∈ R (n*p) ∧ _
    refine ⟨?_,b.mem_fixedRealizationField fixb⟩
    exact R_mono (Nat.mul_pos h₀ hp) (Nat.mul_pos hn hp) (Nat.mul_dvd_mul_right dvd _) (a.dilate_mem_weak h₀ hp)
  exact ⟨D,inf_le_left,bounded_subfield_degree_double hn hp (K.principal_le_fixedField hn)
    (K.fixedField_le_weak hn) old (D.principal_le_fixedField _) (D.fixedField_le_weak _) new
    (K.new_dilate hn hp a exc fix indep)⟩

theorem double {n₀ : ℕ} (h₀ : 0<n₀) (hn : 0<n) (hp : 0<p) (hl : 0<ℓ)
    [FiniteDimensional base (R (n*p))] (a : BoundedForm (2*n₀)) (dvd : n₀∣n)
    (inv : Gamma (2*n₀) ≤ stabilizer (a.f^ℓ)) (exc : a.f ∉ congruence 0)
    (K : KummerKernel (2*n) ℓ) (fix : K.group ≤ stabilizer a.f) (indep : K.EdgeLift p) :
    ∃ D : KummerKernel (2*(n*p)) ℓ, D.group ≤ K.group ∧
      2*K.relativeDegree hn ≤ D.relativeDegree (Nat.mul_pos hn hp) :=
  K.double_of_actions h₀ hn hp a dvd (a.principalActions_of_power hl inv) exc fix indep

end KummerKernel
end OggCES.CDT.WeakFields
