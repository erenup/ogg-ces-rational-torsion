import OggCES.PicardLocalTriviality

/-! Pullback of Cartier equations and line-bundle transition functions
along a morphism of integral schemes carrying generic point to generic point. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
  (hg : f (genericPoint X) = genericPoint Y)

def genericHom : Y.functionField →+* X.functionField :=
  ((Y.presheaf.stalkCongr (Inseparable.of_eq hg.symm)).hom ≫ f.stalkMap (genericPoint X)).hom

set_option backward.isDefEq.respectTransparency false in
theorem genericHom_stalk (x : X) (b : Y.presheaf.stalk (f x)) :
    genericHom f hg (algebraMap _ Y.functionField b) =
      algebraMap _ X.functionField (f.stalkMap x b) := by
  have e : Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫
      Y.presheaf.stalkSpecializes ((Inseparable.of_eq hg.symm).ge) ≫ f.stalkMap (genericPoint X) =
      f.stalkMap x ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    rw [← Category.assoc,TopCat.Presheaf.stalkSpecializes_comp]
    exact f.stalkSpecializes_stalkMap _ _ (genericPoint_specializes x)
  exact congrArg (fun t : Y.presheaf.stalk (f x) ⟶ X.functionField ↦ t.hom b) e

theorem genericHom_eval (U : Y.Opens) (x : X) (hx : f x ∈ U) (r : Γ(Y,U)) :
    genericHom f hg (LineFrames.evalAt U ⟨f x,hx⟩ r) = LineFrames.evalAt (f ⁻¹ᵁ U) ⟨x,hx⟩ (f.app U r) := by
  change genericHom f hg (algebraMap _ Y.functionField (Y.presheaf.germ U (f x) hx r)) = _
  rw [genericHom_stalk,Scheme.Hom.germ_stalkMap_apply]
  rfl

def genericUnits : Y.functionFieldˣ →* X.functionFieldˣ := Units.map (genericHom f hg).toMonoidHom

theorem genericUnits_regular (x : X) (u : Y.functionFieldˣ) (hu : u ∈ regularUnits Y (f x)) :
    genericUnits f hg u ∈ regularUnits X x := by
  obtain ⟨b,rfl⟩ := hu
  exact ⟨Units.map (f.stalkMap x).hom.toMonoidHom b,Units.ext (genericHom_stalk f hg x b.val).symm⟩

def fiberPull (x : X) : Fiber Y (f x) →* Fiber X x :=
  QuotientGroup.map _ _ (genericUnits f hg) (fun _ h ↦ genericUnits_regular f hg _ _ h)

theorem fiberPull_equation (x : X) (u : Y.functionFieldˣ) :
    fiberPull f hg x (equation Y (f x) u) = equation X x (genericUnits f hg u) := rfl

def divisorPull : divisors Y →* divisors X where
  toFun D := ⟨fun x ↦ fiberPull f hg x (D.val (f x)),fun x ↦ by
    obtain ⟨U,u,hx,eq⟩ := D.property (f x)
    exact ⟨f ⁻¹ᵁ U,genericUnits f hg u,hx,fun z hz ↦
      (congrArg (fiberPull f hg z) (eq (f z) hz)).trans (fiberPull_equation f hg z u)⟩⟩
  map_one' := Subtype.ext (funext fun x ↦ map_one (fiberPull f hg x))
  map_mul' a b := Subtype.ext (funext fun x ↦ map_mul (fiberPull f hg x) _ _)

theorem divisorPull_principal (u : Y.functionFieldˣ) : divisorPull f hg (principalCartier Y u) =
    principalCartier X (genericUnits f hg u) := rfl

def cartierClassPull : Classes Y →* Classes X :=
  QuotientGroup.map _ _ (divisorPull f hg) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨genericUnits f hg u,(divisorPull_principal f hg u).symm⟩)

def LineFrames.pull (A : LineFrames Y) : LineFrames X where
  chart x := f ⁻¹ᵁ A.chart (f x)
  mem_chart x := A.mem_chart (f x)
  transition x y := ⟨genericUnits f hg (A.transition (f x) (f y)).val,
    fun z hz ↦ genericUnits_regular f hg z _ ((A.transition _ _).property (f z) hz)⟩
  cocycle x y z := (map_mul (genericUnits f hg) _ _).symm.trans (congrArg _ (A.cocycle (f x) (f y) (f z)))

theorem LineFrames.pull_frame (A : LineFrames Y) (x : X) :
    (A.pull f hg).rationalFrame x = genericUnits f hg (A.rationalFrame (f x)) := by
  change genericUnits f hg (A.transition (f x) (f (genericPoint X))).val = _
  rw [hg]; rfl

theorem LineFrames.pull_divisor (A : LineFrames Y) : (A.pull f hg).divisor = divisorPull f hg A.divisor := by
  apply Subtype.ext
  funext x
  exact (congrArg (equation X x) (A.pull_frame f hg x)).trans (fiberPull_equation f hg x _).symm

theorem LineFrames.pull_class (A : LineFrames Y) : (A.pull f hg).classOf = cartierClassPull f hg A.classOf :=
  congrArg (QuotientGroup.mk' _) (A.pull_divisor f hg)

end OggCES.J0.CurveCartier
