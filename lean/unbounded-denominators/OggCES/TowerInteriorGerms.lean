module
public import OggCES.GammaZeroRationalFixed
public import OggCES.TowerRootEquations

/-! Faithful realization of the whole arithmetic Fourier tower at each
interior complex point, compatible with every meromorphic representative. -/

@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier
open Filter Function UpperHalfPlane ModularForm TraceCongruence
open scoped Topology MatrixGroups

def towerRepresentative (a : tower) := (TowerGenerator.value_surjective a).choose

@[simp] theorem representative_value (a : tower) : (towerRepresentative a).value = a :=
  (TowerGenerator.value_surjective a).choose_spec

private theorem vanishes {I : Type*} [Fintype I] (s : I → TowerGenerator) (p : MvPolynomial I ℤ)
    (hp : MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun i ↦ (s i).value) p = 0) (z : ℍ) :
    ∀ᶠ q in 𝓝[≠] (z:ℂ), MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i ↦ (s i).f (ofComplex q)) p = 0 :=
  meromorphicOrderAt_eq_top_iff.mp ((TowerGenerator.relation_order_iff s p).mp hp z)

/-- Every polynomial identity on the tower remains an identity of germs
at a chosen interior point, including points where a meromorphic value
was assigned by totalized division. -/
def interiorGerm (z : ℍ) : tower →+* DiscCenter.germs (z:ℂ) where
  toFun a := DiscCenter.germOf (z:ℂ) ((towerRepresentative a).f ∘ ofComplex) ((towerRepresentative a).modular.2.1 z)
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (vanishes (fun _ : Fin 1 ↦ towerRepresentative 0) (MvPolynomial.X 0) (by simp) z).mono
      (fun _ h ↦ by simpa using h)
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (vanishes (fun _ : Fin 1 ↦ towerRepresentative 1) (MvPolynomial.X 0 - 1) (by simp) z).mono
      (fun _ h ↦ by simpa [sub_eq_zero] using h)
  map_add' a b := by
    let s : Fin 3 → TowerGenerator := ![towerRepresentative (a+b),towerRepresentative a,towerRepresentative b]
    let p : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0 - (MvPolynomial.X 1 + MvPolynomial.X 2)
    have h := vanishes s p (by simp [s,p]) z
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h] with t eqn
    simpa [s,p,sub_eq_zero] using eqn
  map_mul' a b := by
    let s : Fin 3 → TowerGenerator := ![towerRepresentative (a*b),towerRepresentative a,towerRepresentative b]
    let p : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0 - MvPolynomial.X 1 * MvPolynomial.X 2
    have h := vanishes s p (by simp [s,p]) z
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h] with t eqn
    simpa [s,p,sub_eq_zero] using eqn

theorem interiorGerm_generator (z : ℍ) (i : TowerGenerator) :
    interiorGerm z i.value = DiscCenter.germOf (z:ℂ) (i.f ∘ ofComplex) (i.modular.2.1 z) := by
  let s : Fin 2 → TowerGenerator := ![towerRepresentative i.value,i]
  let p : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 - MvPolynomial.X 1
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [vanishes s p (by simp [s,p]) z] with t eqn
  simpa [s,p,sub_eq_zero] using eqn
end OggCES.J0.CongruenceFourier
