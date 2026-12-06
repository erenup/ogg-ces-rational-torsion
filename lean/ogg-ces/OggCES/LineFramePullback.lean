import OggCES.CartierDominantPullback

/-! Comparison between pullback of Cartier frames and extension of
scalars in the category of module sheaves on an integral scheme. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier.LineFrames
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
  (hg : f (genericPoint X) = genericPoint Y) (A : LineFrames Y)
local notation "B" => A.pull f hg
local notation "pushB" => CategoryTheory.Functor.obj (Scheme.Modules.pushforward f) (lineSheaf (A.pull f hg))

def pullSection (U : Y.Opens) : Γ(A.lineSheaf,U) →ₗ[Γ(Y,U)] Γ(pushB,U) where
  toFun s := ⟨fun x ↦ genericHom f hg (s.val ⟨f x.val,x.property⟩),
    fun x y ↦ congrArg _ (s.property.1 _ _),fun x ↦ by
      obtain ⟨b,hb⟩ := s.property.2 ⟨f x.val,x.property⟩
      refine ⟨f.stalkMap x.val b,?_⟩
      change genericHom f hg (s.val ⟨f x.val,x.property⟩) =
        ((B).rationalFrame x.val).val * algebraMap _ X.functionField (f.stalkMap x.val b)
      rw [hb,map_mul,A.pull_frame,genericHom_stalk]
      rfl⟩
  map_add' s t := Subtype.ext (funext fun x ↦ map_add (genericHom f hg) _ _)
  map_smul' r s := by
    apply Subtype.ext
    funext x
    change genericHom f hg (evalAt U ⟨f x.val,x.property⟩ r * _) =
      evalAt (f ⁻¹ᵁ U) x (f.app U r) * _
    rw [map_mul]
    exact congrArg (· * _) (genericHom_eval f hg U x.val x.property r)

def toPushforward : A.lineSheaf ⟶ pushB where
  val := {
    app := fun W ↦ ModuleCat.ofHom (X:=Γ(A.lineSheaf,W.unop)) (Y:=Γ(pushB,W.unop))
      (R:=Γ(Y,W.unop)) (pullSection f hg A W.unop)
    naturality := fun _ ↦ by ext s; rfl }

def pullComparison : (Scheme.Modules.pullback f).obj A.lineSheaf ⟶ (B).lineSheaf :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (toPushforward f hg A)

/-- In any rational local basis, scalar extension of a section is the
actual structure-sheaf map on its coefficient. -/
theorem pullSection_frame (x : X) {U : Y.Opens} (h : U ≤ A.chart (f x)) (r : Γ(Y,U)) :
    pullSection f hg A U (A.localFrame (f x) h r) =
      (B).localFrame x (f.preimage_mono h) (f.app U r) := by
  apply Subtype.ext
  funext y
  change genericHom f hg ((A.rationalFrame (f x)).val * evalAt U ⟨f y.val,y.property⟩ r) =
    ((B).rationalFrame x).val * evalAt (f ⁻¹ᵁ U) y (f.app U r)
  rw [map_mul,A.pull_frame]
  exact congrArg (_ * ·) (genericHom_eval f hg U y.val y.property r)

end OggCES.J0.CurveCartier.LineFrames
