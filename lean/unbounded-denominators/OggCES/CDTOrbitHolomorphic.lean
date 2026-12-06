module
public import OggCES.CDTOrbitDenominators
public import OggCES.TowerAnalyticRepresentatives

/-! Holomorphic representatives of the polynomial ring in the arithmetic
j-orbit, with equality of their values in the full Fourier tower. -/
@[expose] public section
noncomputable section
namespace OggCES.J0.CongruenceFourier.TowerGenerator
open Function Filter UpperHalfPlane ModularForm MvPolynomial LaurentEvaluation TraceCongruence
open scoped Manifold MatrixGroups Topology

theorem polynomial_representative {I : Type*} [Fintype I] (s : I → TowerGenerator)
    (P : MvPolynomial I ℤ) :
    ∃ j : TowerGenerator, j.value = evZ (fun i ↦ (s i).value) P ∧
      j.f = fun z ↦ evZ (fun i ↦ (s i).f z) P := by
  classical
  obtain ⟨w,x,hx⟩ := common_width s
  choose Y ym yv ye using fun i ↦ (hx i).1.evaluates
  let F := fun z ↦ evZ (fun i ↦ (s i).f z) P
  let B := fun q ↦ evZ (fun i ↦ Y i q) P
  let A := evZ x P
  have hA : A ∈ fieldAtWidth w := by
    let v (i : I) : fieldAtWidth w := ⟨x i,Subfield.subset_closure ⟨(s i).f,(s i).modular,(hx i).1⟩⟩
    have e : ((evZ v P : fieldAtWidth w) : Laurent) = A := map_evZ (fieldAtWidth w).subtype v P
    rw [← e]; exact (evZ v P).property
  have reg : IsCongruenceMeromorphicFunction F := by
    dsimp only [F]
    clear hA A B F
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [evZ,eval₂Hom_C,Int.coe_castRingHom]
      exact (constantGenerator (a:algebraicConstants)).modular
    | add p q hp hq => simpa only [map_add] using modular_binary (·+·) (fun h k ↦ h.add k) hp hq
    | mul_X p i hp =>
      simpa only [evZ,map_mul,eval₂Hom_X'] using modular_binary (·*·) (fun h k ↦ h.mul k) hp (s i).modular
  have rep : Represents w F A := by
    apply represents_of_evaluation w.property hA (Y := B) (eval_meromorphic ym P)
    · intro z; simp only [F,B,yv]; rfl
    · filter_upwards [eventually_all.mpr ye,self_mem_nhdsWithin] with q all nq
      rw [show classicalLaurent A = _ from map_evZ classicalLaurent x P]
      exact eval_laurent (show q ≠ 0 from nq) all P
  refine ⟨⟨w,F,reg,A,rep⟩,Subtype.ext ?_,rfl⟩
  change embedAt w.property A = tower.subtype (evZ _ P)
  simp only [A,map_evZ,fun i ↦ (hx i).2]
  rfl

end OggCES.J0.CongruenceFourier.TowerGenerator

namespace OggCES.CDT.WeakFields
open J0 J0.CongruenceFourier J0.CongruenceFourier.TowerGenerator MvPolynomial UpperHalfPlane ModularForm
open scoped MatrixGroups Manifold

def HolomorphicRepresentative (x : PuiseuxAmbient) : Prop :=
  ∃ i : TowerGenerator, MDiff i.f ∧ i.value.val = x

private theorem hol_const (a : algebraicConstants) : HolomorphicRepresentative (HahnSeries.C (a:ℂ)) :=
  ⟨constantGenerator a,mdifferentiable_const,constantGenerator_val a⟩

theorem polynomial_orbit_holomorphic {x : PuiseuxAmbient} (hx : x ∈ Subring.closure orbitTowerGenerators) :
    HolomorphicRepresentative x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x h =>
    rcases h with ⟨a,rfl⟩|⟨N,c,rfl⟩
    · exact hol_const a
    · let j := dilatedJGenerator N N.property
      let g := c.out⁻¹
      refine ⟨j.slash g,?_,?_⟩
      · have hol : MDiff j.f := analyticJ_holomorphic.comp (dilate_mdifferentiable _ _)
        exact hol.slash 0 (g : Matrix.GeneralLinearGroup (Fin 2) ℝ)
      · simpa only [j,g,modularSlash_value] using! (laurentAt_branch N.property c).symm
  | zero => simpa using hol_const 0
  | one => simpa using hol_const 1
  | neg x hx h =>
    obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨j,hv,hf⟩ := polynomial_representative (fun _ : Fin 1 ↦ i) (-X 0)
    exact ⟨j,by simpa [hf,evZ] using! hi.neg,by simp [hv,evZ]⟩
  | add x y hx hy h k =>
    obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨k,hk,rfl⟩ := k
    obtain ⟨j,hv,hf⟩ := polynomial_representative (![i,k] : Fin 2 → TowerGenerator) (X 0+X 1)
    exact ⟨j,by simpa [hf,evZ] using! hi.add hk,by simp [hv,evZ]⟩
  | mul x y hx hy h k =>
    obtain ⟨i,hi,rfl⟩ := h
    obtain ⟨k,hk,rfl⟩ := k
    obtain ⟨j,hv,hf⟩ := polynomial_representative (![i,k] : Fin 2 → TowerGenerator) (X 0*X 1)
    exact ⟨j,by simpa [hf,evZ] using! hi.mul hk,by simp [hv,evZ]⟩

end OggCES.CDT.WeakFields

