module

public import OggCES.TowerGenerators
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Finite integer polynomial relations between arithmetic meromorphic
generators transfer in both directions under every SL₂(ℤ) slash. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CongruenceFourier.TowerGenerator

open MvPolynomial Filter Function UpperHalfPlane ModularForm LaurentEvaluation AnalyticPoles
open scoped MatrixGroups Topology

abbrev evZ {I A : Type*} [CommRing A] (a : I → A) : MvPolynomial I ℤ →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) a

theorem map_evZ {I A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : I → A) (P : MvPolynomial I ℤ) :
    φ (evZ a P) = evZ (fun i ↦ φ (a i)) P := by
  rw [evZ,MvPolynomial.map_eval₂Hom,Subsingleton.elim (φ.comp (Int.castRingHom A)) (Int.castRingHom B)]

theorem eval_meromorphic {I : Type*} {A : I → ℂ → ℂ} {z : ℂ} (hm : ∀ i, MeromorphicAt (A i) z)
    (P : MvPolynomial I ℤ) : MeromorphicAt (fun q ↦ evZ (fun i ↦ A i q) P) z := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [evZ,eval₂Hom_C] using MeromorphicAt.const ((Int.castRingHom ℂ) a) z
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [evZ,map_mul,eval₂Hom_X'] using! hp.mul (hm i)

theorem eval_laurent {I : Type*} {U : I → LaurentSeries ℂ} {q : ℂ} (nq : q ≠ 0)
    {v : I → ℂ} (h : ∀ i, Evaluates (U i) q (v i)) (P : MvPolynomial I ℤ) :
    Evaluates (evZ U P) q (evZ v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [evZ,evZ,eval₂Hom_C,eval₂Hom_C]
    simpa only [map_intCast,Int.coe_castRingHom] using eval_C (a:ℂ) q
  | add p r hp hr => simpa only [map_add] using hp.add hr
  | mul_X p i hp => simpa only [evZ,map_mul,eval₂Hom_X'] using hp.mul nq (h i)

private def polynomialFunction {I : Type*} (s : I → TowerGenerator) (P : MvPolynomial I ℤ) (z : ℍ) :=
  evZ (fun i ↦ (s i).f z) P

/-- A finite polynomial relation in the arithmetic tower is exactly
vanishing of the corresponding function as a meromorphic germ everywhere. -/
theorem relation_order_iff {I : Type*} [Fintype I] (s : I → TowerGenerator) (P : MvPolynomial I ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun i ↦ (s i).value) P = 0 ↔
      ∀ z : ℍ, order (fun t : ℍ ↦ MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i ↦ (s i).f t) P) z = ⊤ := by
  classical
  obtain ⟨w,x,hx⟩ := common_width s
  choose Y ym yv ye using fun i ↦ (hx i).1.evaluates
  let F := polynomialFunction s P
  let B := fun q ↦ evZ (fun i ↦ Y i q) P
  let A := evZ x P
  have e1 : tower.subtype (evZ (fun i ↦ (s i).value) P) = embedAt w.property A := by
    simp only [A,map_evZ,fun i ↦ (hx i).2]
    rfl
  have e2 : classicalLaurent A = evZ (fun i ↦ classicalLaurent (x i)) P := map_evZ _ x P
  have iffA : evZ (fun i ↦ (s i).value) P = 0 ↔ classicalLaurent A = 0 := by
    rw [← (map_eq_zero tower.subtype),e1,map_eq_zero (embedAt w.property),map_eq_zero classicalLaurent]
  have mF (z : ℍ) : MeromorphicAt (F ∘ ofComplex) (z : ℂ) :=
    eval_meromorphic (fun i ↦ (s i).modular.2.1 z) P
  have mB : MeromorphicAt B 0 := eval_meromorphic ym P
  have vF (z : ℍ) : F z = B (Periodic.qParam w z) := by simp only [F,B,polynomialFunction,yv]
  have ge : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Evaluates (classicalLaurent A) q (B q) := by
    filter_upwards [eventually_all.mpr ye,self_mem_nhdsWithin] with q all nq
    rw [e2]
    exact eval_laurent (show q ≠ 0 from nq) all P
  change evZ (fun i ↦ (s i).value) P = 0 ↔ ∀ z : ℍ, order F z = ⊤
  rw [iffA,← cusp_zero_iff mF w.property mB vF]
  constructor
  · intro zero
    filter_upwards [ge] with q eqn
    rw [zero] at eqn
    exact eqn.unique (by simp)
  · intro van
    apply eq_zero_of_zero_germ
    filter_upwards [ge,van] with q eqn zero
    exact zero ▸ eqn

/-- Every finite polynomial relation transfers both ways. In particular
slash never sends a nonzero algebraic denominator to zero. -/
theorem slash_relation_iff {I : Type*} [Fintype I] (g : SL(2,ℤ)) (s : I → TowerGenerator)
    (P : MvPolynomial I ℤ) :
    MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun i ↦ (s i).value) P = 0 ↔
      MvPolynomial.eval₂Hom (Int.castRingHom tower) (fun i ↦ ((s i).slash g).value) P = 0 := by
  rw [relation_order_iff s P,relation_order_iff (fun i ↦ (s i).slash g) P]
  let F := polynomialFunction s P
  have eqn : polynomialFunction (fun i ↦ (s i).slash g) P = F ∣[(0:ℤ)] g := by
    ext z
    simp only [F,polynomialFunction,slash_f,SL_slash_apply,neg_zero,zpow_zero,mul_one]
  change (∀ z : ℍ, order F z = ⊤) ↔ ∀ z : ℍ, order (polynomialFunction (fun i ↦ (s i).slash g) P) z = ⊤
  simp only [eqn,slash_order]
  exact ⟨fun e z ↦ e _,fun e z ↦ by simpa using e (g⁻¹ • z)⟩

theorem value_eq_of_function_eq (i j : TowerGenerator) (e : i.f = j.f) : i.value = j.value := by
  let s : Fin 2 → TowerGenerator := ![i,j]
  let P : MvPolynomial (Fin 2) ℤ := X 0 - X 1
  have evalv : evZ (fun k ↦ (s k).value) P = i.value-j.value := by simp [evZ,P,s]
  have evalf (z : ℍ) : evZ (fun k ↦ (s k).f z) P = 0 := by simp [evZ,P,s,e]
  have zero := (relation_order_iff s P).mpr (fun z ↦ by
    change meromorphicOrderAt ((fun t ↦ evZ (fun k ↦ (s k).f t) P) ∘ ofComplex) (z:ℂ) = ⊤
    simp only [evalf]
    exact meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ ↦ rfl))
  exact sub_eq_zero.mp (evalv.symm.trans zero)

end OggCES.J0.CongruenceFourier.TowerGenerator
