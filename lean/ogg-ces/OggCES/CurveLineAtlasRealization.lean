import OggCES.CurveLineAtlas

/-! The sheaf obtained from the regular transition functions of an arbitrary
locally free rank-one module is the original module sheaf. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier.RankOneAtlas
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X : Scheme.{0}} [IsIntegral X] {M : X.Modules} (L : RankOneAtlas M)
attribute [local instance] LineFrames.objectModule LineFrames.fractionModule

/-- The rational value of a section, evaluated in the chosen generic frame. -/
def valueAt (U : X.Opens) (s : Γ(M,U)) (x : U) : X.functionField :=
  let _ : Nonempty U := ⟨x⟩
  L.genericValue U s

def embed (U : X.Opens) : Γ(M,U) →ₗ[Γ(X,U)] L.frames.sections U where
  toFun s := ⟨L.valueAt U s,⟨fun _ _ ↦ rfl,fun x ↦ by
    let _ : Nonempty U := ⟨x⟩
    let W := U⊓L.chart x
    let _ : Nonempty W := ⟨⟨x.val,x.property,L.mem_chart x⟩⟩
    let j : W ⟶ U := homOfLE inf_le_left
    let t := (L.basis x W inf_le_right).symm (M.presheaf.map j.op s)
    refine ⟨X.presheaf.germ W x ⟨x.property,L.mem_chart x⟩ t,?_⟩
    rw [L.frameValue,X.algebraMap_germ_eq_germToFunctionField (U:=W) (x:=x.val) (show x.val∈W from ⟨x.property,L.mem_chart x⟩) t]
    change L.genericValue U s=L.generatorValue x*X.germToFunctionField W t
    rw [←L.genericValue_basis x (U:=W) inf_le_right t,LinearEquiv.apply_symm_apply]
    exact (L.genericValue_restrict j s).symm⟩⟩
  map_add' s t := Subtype.ext (funext fun x ↦ by
    let _ : Nonempty U := ⟨x⟩
    exact L.genericValue_add U s t)
  map_smul' (r : Γ(X,U)) (s : Γ(M,U)) := by
    apply Subtype.ext
    funext x
    let _ : Nonempty U := ⟨x⟩
    change L.genericValue U (r • s)=LineFrames.evalAt U x r * L.genericValue U s
    rw [L.genericValue_smul]
    exact congrArg (· * L.genericValue U s) (X.algebraMap_germ_eq_germToFunctionField x.property r).symm

theorem embed_natural {U V : X.Opens} (j : U ⟶ V) (s : Γ(M,V)) :
    L.frames.lineSheaf.presheaf.map j.op (L.embed V s)=L.embed U (M.presheaf.map j.op s) := by
  apply Subtype.ext
  funext x
  let _ : Nonempty U := ⟨x⟩
  let _ : Nonempty V := ⟨j x⟩
  exact (L.genericValue_restrict j s).symm

def embedHom : M ⟶ L.frames.lineSheaf where
  val := {
    app := fun U ↦ ModuleCat.ofHom (L.embed U.unop)
    naturality := fun j ↦ by ext s;exact L.embed_natural j.unop s |>.symm }

theorem embed_basis (i : X) (U : X.Opens) (h : U≤L.chart i) (r : Γ(X,U)) :
    L.embed U (L.basis i U h r)=L.frames.localFrame i h r := by
  apply Subtype.ext
  funext x
  let _ : Nonempty U := ⟨x⟩
  change L.genericValue U (L.basis i U h r)=(L.frames.rationalFrame i).val*LineFrames.evalAt U x r
  rw [L.genericValue_basis,L.frameValue]
  exact congrArg (L.generatorValue i * ·) (X.algebraMap_germ_eq_germToFunctionField x.property r).symm

theorem embed_local_bijective (i : X) (U : X.Opens) (h : U≤L.chart i) :
    Function.Bijective (L.embed U) := by
  let a := L.basis i U h
  let b := L.frames.localFrame i h
  have e : (L.embed U : Γ(M,U) → L.frames.sections U) = b ∘ a.symm := by
    funext s
    have es := L.embed_basis i U h (a.symm s)
    change L.embed U (a (a.symm s))=b (a.symm s) at es
    rwa [LinearEquiv.apply_symm_apply] at es
  rw [e]
  exact b.bijective.comp a.symm.bijective

/-- Local trivializations detect the comparison isomorphism on arbitrary opens,
by the separatedness and gluing axioms for the two module sheaves. -/
theorem embed_bijective (U : X.Opens) : Function.Bijective (L.embed U) := by
  classical
  let V := fun x : U ↦ U⊓L.chart x
  let i := fun x : U ↦ homOfLE (inf_le_left : V x≤U)
  have cover : U ≤ iSup V := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hy,L.mem_chart y⟩
  have localB (x : U) := L.embed_local_bijective x (V x) inf_le_right
  let S : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  let T : TopCat.Sheaf Ab X := ⟨L.frames.lineSheaf.presheaf,L.frames.lineSheaf.isSheaf⟩
  constructor
  · intro s t est
    apply S.eq_of_locally_eq' V U i cover
    intro x
    apply (localB x).injective
    exact (L.embed_natural (i x) s).symm.trans ((congrArg (T.obj.map (i x).op) est).trans (L.embed_natural (i x) t))
  · intro f
    choose s hs using fun x ↦ (localB x).surjective (T.obj.map (i x).op f)
    have comp : TopCat.Presheaf.IsCompatible S.obj V s := by
      intro x y
      let j := Opens.infLELeft (V x) (V y)
      let k := Opens.infLERight (V x) (V y)
      apply (L.embed_local_bijective x (V x⊓V y) (inf_le_left.trans inf_le_right)).injective
      rw [←L.embed_natural j,←L.embed_natural k,hs x,hs y]
      change T.obj.map j.op (T.obj.map (i x).op f)=T.obj.map k.op (T.obj.map (i y).op f)
      rfl
    obtain ⟨s₀,e,_⟩ := S.existsUnique_gluing' V U i cover s comp
    refine ⟨s₀,T.eq_of_locally_eq' V U i cover _ _ (fun x ↦ ?_)⟩
    have ex : M.presheaf.map (i x).op s₀=s x := e x
    exact (L.embed_natural (i x) s₀).trans ((congrArg (L.embed (V x)) ex).trans (hs x))

/-- A genuine isomorphism of module sheaves on the scheme, not just of
their generic fibers or their sets of local generators. -/
def realization : M ≅ L.frames.lineSheaf := by
  let _ : IsIso L.embedHom := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (L.embed_bijective U)
  exact asIso L.embedHom

end OggCES.J0.CurveCartier.RankOneAtlas
