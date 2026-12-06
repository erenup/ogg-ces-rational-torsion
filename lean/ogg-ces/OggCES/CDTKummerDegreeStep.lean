import OggCES.CDTKummerIntermediateFields
import OggCES.CDTKummerPrincipalActions

/-! Degree doubling for the bounded subfields with elementary abelian
monodromy attached to one Kummer radical. -/

section
noncomputable section
namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.TraceCongruence CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups
set_option maxHeartbeats 2200000

private abbrev carrierModule {k L : Type*} [Field k] [Field L] [Algebra k L]
    (U : IntermediateField k L) : Module k U := inferInstance

local instance (priority := 2100) boundedIntermediateModule (U : IntermediateField base PuiseuxAmbient) : Module base U :=
  carrierModule U

attribute [local instance 2000] rModule mModule

theorem bounded_subfield_degree_double {n k : ℕ} (hn : 0<n) (hk : 0<k)
    [FiniteDimensional base (R (n*k))] {U V : IntermediateField base PuiseuxAmbient}
    (mU : M n ≤ U) (uR : U ≤ R n) (uV : U ≤ V) (mV : M (n*k) ≤ V) (vR : V ≤ R (n*k))
    {x : PuiseuxAmbient} (mem : x∈V) (new : x ∉ U ⊔ M (n*k)) :
    2*(Module.finrank base U/Module.finrank base (M n)) ≤
      Module.finrank base V/Module.finrank base (M (n*k)) := by
  have mn : M n ≤ M (n*k) := M_mono hn (Nat.mul_pos hn hk) (dvd_mul_right _ _)
  have _ : FiniteDimensional base V := intermediate_finite vR
  have _ : FiniteDimensional (M n) (principalOverPrincipal hn hk) :=
    finite_extend_of_le mn (mV.trans vR)
  apply relative_degree_double mU mn uV mV _ mem new
  exact (weak_principal_linearDisjoint hn hk).of_le_left
    (show IntermediateField.extendScalars mU ≤ weakOverPrincipal n from uR)

def BoundedForm.weaken {n m : ℕ} (a : BoundedForm n) (dvd : n∣m) : BoundedForm m :=
  { a with width := a.width.trans dvd, divides := a.divides.trans dvd }

namespace KummerKernel
variable {m n ℓ p : ℕ}

def relativeDegree (hn : 0<n) (K : KummerKernel (2*n) ℓ) : ℕ :=
  Module.finrank base (K.fixedField hn)/Module.finrank base (M n)

private theorem positive_relative_quotient {k L : Type*} [Field k] [Field L] [Algebra k L]
    {A B : IntermediateField k L} (h : A ≤ B) [FiniteDimensional k B] :
    0 < Module.finrank k B / Module.finrank k A := by
  let _ : FiniteDimensional k A := intermediate_finite h
  let f := IntermediateField.inclusion h
  exact Nat.div_pos (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective)
    (finite_field_rank_pos k A)

theorem relativeDegree_pos (hn : 0<n) (K : KummerKernel (2*n) ℓ)
    [FiniteDimensional base (R n)] : 0<K.relativeDegree hn := by
  let _ : FiniteDimensional base (K.fixedField hn) := intermediate_finite (K.fixedField_le_weak hn)
  exact positive_relative_quotient (K.principal_le_fixedField hn)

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
