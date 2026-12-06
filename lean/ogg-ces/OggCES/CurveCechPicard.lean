import OggCES.CartierUnitCocycles

/-! Transition functions for line bundles on the proper Fourier curve.
The equivalence relation is the usual change of frames on the common
refinement of two trivializing covers. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite
open scoped Topology
variable (X : Scheme.{0}) [IsIntegral X]

/-- Rank-one transition matrices over the structure sheaf. The rational
notation is legitimate by `unitEquiv` on each (nonempty) overlap. -/
structure LineFrames where
  chart : X → X.Opens
  mem_chart : ∀ i, i∈chart i
  transition : ∀ i j, regularOn X (chart i⊓chart j)
  cocycle : ∀ i j k, (transition i j).val*(transition j k).val=(transition i k).val

namespace LineFrames
variable {X} (A : LineFrames X)

theorem chart_generic (i : X) : genericPoint X ∈ A.chart i :=
  ((genericPoint_spec X).mem_open_set_iff (A.chart i).isOpen).mpr ⟨i,trivial,A.mem_chart i⟩

/-- The transition functions as units of the genuine rings of regular
sections of the scheme. -/
def regularTransition (i j : X) : Γ(X,A.chart i⊓A.chart j)ˣ :=
  let _ : Nonempty (A.chart i⊓A.chart j : X.Opens) := ⟨⟨genericPoint X,A.chart_generic i,A.chart_generic j⟩⟩
  (unitEquiv X _).symm (A.transition i j)

/-- Choice of a rational frame using the chart indexed by the generic point. -/
def rationalFrame (i : X) : X.functionFieldˣ := (A.transition i (genericPoint X)).val

theorem transition_ratio (i j : X) :
    (A.transition i j).val=A.rationalFrame i/A.rationalFrame j :=
  eq_div_iff_mul_eq'.mpr (A.cocycle i j _)

theorem frame_eq (i y : X) (h : y∈A.chart i) :
    equation X y (A.rationalFrame y)=equation X y (A.rationalFrame i) := by
  apply QuotientGroup.eq.mpr
  convert (A.transition i y).property y ⟨h,A.mem_chart y⟩ using 1
  rw [A.transition_ratio,div_eq_mul_inv,mul_comm]

/-- The Cartier divisor of the rational frame of a line bundle. -/
def divisor : divisors X :=
  ⟨fun x ↦ equation X x (A.rationalFrame x),fun x ↦
    ⟨A.chart x,A.rationalFrame x,A.mem_chart x,A.frame_eq x⟩⟩

def classOf : Classes X := QuotientGroup.mk' _ A.divisor

/-- Isomorphism by rescaling all frames by regular units on the pairwise
common refinement of the two trivializing covers. -/
def Isomorphic (B : LineFrames X) : Prop :=
  ∃ s : ∀ i, regularOn X (A.chart i⊓B.chart i), ∀ i j,
    (A.transition i j).val=(s i).val*(B.transition i j).val/(s j).val

theorem isomorphic_iff_class (B : LineFrames X) : A.Isomorphic B ↔ A.classOf=B.classOf := by
  classical
  let e := genericPoint X
  constructor
  · rintro ⟨s,hs⟩
    apply QuotientGroup.eq.mpr
    let c := (s e).val
    refine ⟨c,Subtype.ext (funext fun x ↦ ?_)⟩
    have ratio : A.rationalFrame x=(s x).val*B.rationalFrame x/c := hs x e
    have reg : equation X x (s x).val=1 :=
      (QuotientGroup.eq_one_iff _).mpr ((s x).property x ⟨A.mem_chart x,B.mem_chart x⟩)
    change equation X x c=(equation X x (A.rationalFrame x))⁻¹*equation X x (B.rationalFrame x)
    rw [ratio,map_div,map_mul,reg]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv,ofMul_div,ofMul_one]
    abel
  · intro eqn
    obtain ⟨c,hc⟩ := QuotientGroup.eq.mp eqn
    let r := fun i ↦ A.rationalFrame i/B.rationalFrame i*c
    have reg (i : X) : r i∈regularOn X (A.chart i⊓B.chart i) := by
      intro y hy
      have h := congrArg (fun d : divisors X ↦ d.val y) hc
      change equation X y c=(equation X y (A.rationalFrame y))⁻¹*equation X y (B.rationalFrame y) at h
      rw [A.frame_eq i y hy.1,B.frame_eq i y hy.2] at h
      apply (QuotientGroup.eq_one_iff _).mp
      change equation X y (A.rationalFrame i/B.rationalFrame i*c)=1
      rw [map_mul,map_div,h]
      apply Additive.ofMul.injective
      simp only [ofMul_mul,ofMul_inv,ofMul_div,ofMul_one]
      abel
    refine ⟨fun i ↦ ⟨r i,reg i⟩,fun i j ↦ ?_⟩
    dsimp only [r]
    rw [A.transition_ratio,B.transition_ratio]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel

/-- Isomorphism classes of local trivializations, using the actual
transition functions and the usual common-refinement coboundaries. -/
def isoSetoid : Setoid (LineFrames X) where
  r := Isomorphic
  iseqv := ⟨fun a ↦ (a.isomorphic_iff_class a).mpr rfl,
    fun {a b} h ↦ (b.isomorphic_iff_class a).mpr ((a.isomorphic_iff_class b).mp h).symm,
    fun {a b c} h h' ↦ (a.isomorphic_iff_class c).mpr (((a.isomorphic_iff_class b).mp h).trans ((b.isomorphic_iff_class c).mp h'))⟩

end LineFrames


/-- Choose local equations for a given Cartier divisor without introducing
a new geometric hypothesis. -/
structure Equations (D : divisors X) where
  chart : X → X.Opens
  mem_chart : ∀ i, i∈chart i
  value : X → X.functionFieldˣ
  represents : ∀ i y, y∈chart i → D.val y=equation X y (value i)

def chooseEquations (D : divisors X) : Equations X D := by
  classical
  have loc : LocallyRepresented D.val := D.property
  choose U u xu eqn using loc
  exact ⟨U,xu,u,eqn⟩

namespace Equations
variable {X} {D : divisors X} (L : Equations X D)

theorem ratio_regular (i j : X) : L.value i/L.value j∈regularOn X (L.chart i⊓L.chart j) := by
  intro y hy
  have same := (L.represents j y hy.2).symm.trans (L.represents i y hy.1)
  have mem := QuotientGroup.eq.mp same
  rwa [div_eq_mul_inv,mul_comm]

/-- The atlas of line bundle transition functions attached to the divisor. -/
def frames : LineFrames X where
  chart := L.chart
  mem_chart := L.mem_chart
  transition i j := ⟨L.value i/L.value j,L.ratio_regular i j⟩
  cocycle _ _ _ := div_mul_div_cancel _ _ _

theorem class_frames :
    L.frames.classOf=QuotientGroup.mk' (principalCartier X).range D := by
  apply QuotientGroup.eq.mpr
  refine ⟨L.value (genericPoint X),Subtype.ext (funext fun x ↦ ?_)⟩
  change equation X x (L.value (genericPoint X))=
    (equation X x (L.value x/L.value (genericPoint X)))⁻¹*D.val x
  rw [L.represents x x (L.mem_chart x),map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv,ofMul_div]
  abel

end Equations

/-- Isomorphism classes of line-bundle transition data for the structure
sheaf, with changes of frames checked on a genuine open common refinement. -/
abbrev CechPicard := Quotient (LineFrames.isoSetoid (X:=X))

/-- On an integral scheme local line bundle trivializations modulo changes
of frames are classified by Cartier divisors modulo principal divisors. -/
def cechEquiv : CechPicard X ≃ Classes X :=
  Equiv.ofBijective
    (Quotient.lift LineFrames.classOf (fun {a b} h ↦ (a.isomorphic_iff_class b).mp h))
    ⟨fun z w ↦ Quotient.inductionOn₂ z w (fun a b h ↦ Quotient.sound ((a.isomorphic_iff_class b).mpr h)),by
      intro t
      obtain ⟨D,rfl⟩ := QuotientGroup.mk'_surjective (principalCartier X).range t
      let L := chooseEquations X D
      exact ⟨Quotient.mk _ L.frames,L.class_frames⟩⟩

end OggCES.J0.CurveCartier
