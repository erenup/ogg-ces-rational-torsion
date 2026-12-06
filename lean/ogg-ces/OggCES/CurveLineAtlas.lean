import OggCES.CurveLineSheaf

/-! Local rank-one coordinates and rational sections of an arbitrary
line bundle object in the scheme's category of module sheaves. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} [IsIntegral X]

/-- Local trivializations of an actual module sheaf with one free generator.
Each coordinate map is linear over the ring of sections on that open and
commutes with all restrictions. -/
structure RankOneAtlas (M : X.Modules) where
  chart : X → X.Opens
  mem_chart : ∀ i, i∈chart i
  basis : ∀ i (U : X.Opens), U≤chart i → Γ(X,U) ≃ₗ[Γ(X,U)] Γ(M,U)
  naturality : ∀ i {U V : X.Opens} (j : U ⟶ V) (h : V≤chart i) (s : Γ(X,V)),
    M.presheaf.map j.op (basis i V h s)=basis i U (j.le.trans h) (X.presheaf.map j.op s)

def LineFrames.moduleAtlas (A : LineFrames X) : RankOneAtlas A.lineSheaf :=
  ⟨A.chart,A.mem_chart,fun i _ h ↦ A.localFrame i h,A.localFrame_natural⟩

namespace RankOneAtlas
variable {M : X.Modules} (L : RankOneAtlas M)
local notation "η" => genericPoint X

omit [IsIntegral X] in
theorem coordinate_restrict (i : X) {U V : X.Opens} (j : U ⟶ V) (h : V≤L.chart i) (s : Γ(M,V)) :
    (L.basis i U (j.le.trans h)).symm (M.presheaf.map j.op s)=
      X.presheaf.map j.op ((L.basis i V h).symm s) := by
  apply (L.basis i U _).injective
  rw [LinearEquiv.apply_symm_apply,←L.naturality i j h ((L.basis i V h).symm s),LinearEquiv.apply_symm_apply]

abbrev genericOverlap (U : X.Opens) : X.Opens := U⊓L.chart η

theorem generic_mem {U : X.Opens} [Nonempty U] : η∈U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))

instance genericOverlap_nonempty (U : X.Opens) [Nonempty U] : Nonempty (L.genericOverlap U) :=
  ⟨⟨η,generic_mem,L.mem_chart η⟩⟩

def genericValue (U : X.Opens) [Nonempty U] (s : Γ(M,U)) : X.functionField :=
  X.germToFunctionField (L.genericOverlap U)
    ((L.basis η _ inf_le_right).symm (M.presheaf.map (homOfLE (inf_le_left : L.genericOverlap U≤U)).op s))

theorem genericValue_restrict {U V : X.Opens} [Nonempty U] [Nonempty V] (j : U ⟶ V) (s : Γ(M,V)) :
    L.genericValue U (M.presheaf.map j.op s)=L.genericValue V s := by
  let t : L.genericOverlap U ⟶ L.genericOverlap V := homOfLE (inf_le_inf_right _ j.le)
  let iU : L.genericOverlap U ⟶ U := homOfLE inf_le_left
  let iV : L.genericOverlap V ⟶ V := homOfLE inf_le_left
  have e : M.presheaf.map iU.op (M.presheaf.map j.op s)=M.presheaf.map t.op (M.presheaf.map iV.op s) := by
    rw [←ConcreteCategory.comp_apply,←ConcreteCategory.comp_apply,←Functor.map_comp,←Functor.map_comp]
    rfl
  change X.germToFunctionField _ ((L.basis η _ _).symm (M.presheaf.map iU.op (M.presheaf.map j.op s)))=_
  rw [e,L.coordinate_restrict]
  exact rational_restrict X t _

theorem genericValue_smul (U : X.Opens) [Nonempty U] (r : Γ(X,U)) (s : Γ(M,U)) :
    L.genericValue U (r • s)=X.germToFunctionField U r * L.genericValue U s := by
  let iU : L.genericOverlap U ⟶ U := homOfLE inf_le_left
  unfold genericValue
  rw [Scheme.Modules.map_smul,LinearEquiv.map_smul]
  change X.germToFunctionField _ (X.presheaf.map iU.op r * _)=_
  rw [map_mul,rational_restrict]

theorem genericValue_add (U : X.Opens) [Nonempty U] (s t : Γ(M,U)) :
    L.genericValue U (s+t)=L.genericValue U s+L.genericValue U t := by
  simp only [genericValue,map_add]

instance chart_nonempty (i : X) : Nonempty (L.chart i) := ⟨⟨i,L.mem_chart i⟩⟩

def generatorValue (i : X) : X.functionField :=
  L.genericValue (L.chart i) (L.basis i _ le_rfl 1)

theorem genericValue_basis (i : X) {U : X.Opens} [Nonempty U] (h : U≤L.chart i) (r : Γ(X,U)) :
    L.genericValue U (L.basis i U h r)=L.generatorValue i*X.germToFunctionField U r := by
  have e : L.basis i U h r=r • L.basis i U h 1 := by rw [←map_smul];simp
  rw [e,L.genericValue_smul,mul_comm]
  congr 1
  let j : U ⟶ L.chart i := homOfLE h
  have e1 := L.naturality i j le_rfl (1:Γ(X,L.chart i))
  rw [(X.presheaf.map j.op).hom.map_one] at e1
  rw [←e1]
  exact L.genericValue_restrict j _

theorem generatorValue_ne_zero (i : X) : L.generatorValue i≠0 := by
  intro h
  let V := L.genericOverlap (L.chart i)
  let t : V ⟶ L.chart i := homOfLE inf_le_left
  have e := L.naturality i t le_rfl (1:Γ(X,L.chart i))
  rw [(X.presheaf.map t.op).hom.map_one] at e
  change X.germToFunctionField V ((L.basis η V inf_le_right).symm
    (M.presheaf.map t.op (L.basis i (L.chart i) le_rfl 1)))=0 at h
  rw [e] at h
  have zero := (X.germToFunctionField_injective V) (h.trans (map_zero _).symm)
  have at_i := (L.basis η V inf_le_right).symm.injective (zero.trans (map_zero _).symm)
  exact one_ne_zero ((L.basis i V (t.le.trans le_rfl)).injective (at_i.trans (map_zero _).symm))

def unitGenerator (i : X) : X.functionFieldˣ := Units.mk0 _ (L.generatorValue_ne_zero i)


theorem generatorValue_generic : L.generatorValue η=1 := by
  let U := L.chart η
  let V := L.genericOverlap U
  let j : V ⟶ U := homOfLE inf_le_left
  change X.germToFunctionField V ((L.basis η V inf_le_right).symm
    (M.presheaf.map j.op (L.basis η U le_rfl 1)))=1
  rw [L.naturality η j le_rfl (1:Γ(X,U)),LinearEquiv.symm_apply_apply,
    (X.presheaf.map j.op).hom.map_one,(X.germToFunctionField V).hom.map_one]

def coordinateUnit {R : Type} [CommRing R] (e : R ≃ₗ[R] R) : Rˣ := by
  have h := e.map_smul (e.symm 1) (1:R)
  change e (e.symm 1*1)=e.symm 1*e 1 at h
  rw [mul_one,LinearEquiv.apply_symm_apply] at h
  exact ⟨e 1,e.symm 1,(mul_comm _ _).trans h.symm,h.symm⟩

/-- On an overlap the ratio of the two rational bases is the image of
an invertible regular section; this uses the given bases of the *same*
module sheaf. -/
theorem generatorRatio_regular (i j : X) :
    L.unitGenerator i/L.unitGenerator j∈regularOn X (L.chart i⊓L.chart j) := by
  let V := L.chart i⊓L.chart j
  let _ : Nonempty V := ⟨⟨η,generic_mem,generic_mem⟩⟩
  let e := (L.basis i V inf_le_left).trans (L.basis j V inf_le_right).symm
  let u := coordinateUnit e
  have eu : (L.basis j V inf_le_right) u.val=(L.basis i V inf_le_left) 1 :=
    (L.basis j V inf_le_right).apply_symm_apply _
  have r := congrArg (L.genericValue V) eu
  rw [L.genericValue_basis,L.genericValue_basis,(X.germToFunctionField V).hom.map_one,mul_one] at r
  rw [←unit_image X V]
  refine ⟨u,Units.ext ?_⟩
  change X.germToFunctionField V u.val=L.generatorValue i/L.generatorValue j
  apply (eq_div_iff (L.generatorValue_ne_zero j)).mpr
  exact (mul_comm _ _).trans r

/-- The rank-one module sheaf, with no supplied rational equations, yields
regular multiplicative transition functions for its atlas. -/
def frames : LineFrames X where
  chart := L.chart
  mem_chart := L.mem_chart
  transition i j := ⟨L.unitGenerator i/L.unitGenerator j,L.generatorRatio_regular i j⟩
  cocycle _ _ _ := div_mul_div_cancel _ _ _

theorem frameValue (i : X) : (L.frames.rationalFrame i).val=L.generatorValue i := by
  change (L.unitGenerator i/L.unitGenerator η).val=L.generatorValue i
  rw [Units.val_div_eq_div_val]
  change L.generatorValue i/L.generatorValue η=L.generatorValue i
  rw [L.generatorValue_generic,div_one]

end RankOneAtlas
end OggCES.J0.CurveCartier
