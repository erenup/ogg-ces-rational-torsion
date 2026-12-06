import OggCES.CompactWeilDivisors
import Mathlib.Topology.Sheaves.LocalPredicate

/-! Cartier local equations on the proper normalized curve, in the genuine
quotient of the rational functions by the units of its local rings. -/

section
noncomputable section
namespace OggCES.J0.CurveCartier
open AlgebraicGeometry CategoryTheory IsDedekindDomain TopologicalSpace TopCat Opposite NormalizedCharts GlobalTate CompactWeil
open scoped Topology

variable (X : Scheme.{0}) [IsIntegral X]

/-- Units of the actual local ring inside the intrinsic function field. -/
def regularUnits (x : X) : Subgroup X.functionFieldˣ :=
  (Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom).range

abbrev Fiber (x : X) := X.functionFieldˣ ⧸ regularUnits X x

def equation (x : X) : X.functionFieldˣ →* Fiber X x := QuotientGroup.mk' _

/-- The Cartier divisor sheaf, concretely constructed by sheafifying single
rational equations valued in the local quotients of multiplicative groups. -/
def singleEquation : PrelocalPredicate (X:=X.toTopCat) (fun x ↦ Fiber X x) where
  pred {_} f := ∃ a : X.functionFieldˣ, ∀ y, f y=equation X y.val a
  res {_ _} i _ h := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun y ↦ ha (i y)⟩

def sheaf : TopCat.Sheaf (Type _) X.toTopCat := TopCat.subsheafToTypes (singleEquation X).sheafify

variable (k : Type) [Field k] [CharZero k] (N : ℕ) (hn : N≠0)
local notation "C" => model k N hn
local notation "K" => Scheme.functionField (model k N hn)

theorem order_one (p : closedPoints C) : ∃ u : Kˣ, orderAt k N hn p u.val=1 := by
  let R := (C).presheaf.stalk p.val
  let _ := closed_stalk_dvr k N hn p
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (R:=R)
  let u := Units.mk0 (algebraMap R K t) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht.ne_zero)
  refine ⟨u,?_⟩
  change WithZero.log (Ring.ordFrac R (algebraMap R K t))=1
  rw [Ring.ordFrac_irreducible ht,WithZero.log_exp]

def orderHom (p : closedPoints C) : Kˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (principal k N hn (Additive.ofMul u) p)
  map_one' := by change Multiplicative.ofAdd (principal k N hn 0 p)=1;rw [map_zero];rfl
  map_mul' u v := by
    change Multiplicative.ofAdd (principal k N hn (Additive.ofMul u+Additive.ofMul v) p)=_
    rw [map_add];rfl

theorem order_surjective (p : closedPoints C) : Function.Surjective (orderHom k N hn p) := by
  obtain ⟨u,hu⟩ := order_one k N hn p
  have val : orderHom k N hn p u=Multiplicative.ofAdd 1 := congrArg Multiplicative.ofAdd hu
  intro n
  refine ⟨u^n.toAdd,?_⟩
  rw [map_zpow,val]
  change n.toAdd • (1:ℤ)=n.toAdd
  simp

theorem order_kernel (p : closedPoints C) : (orderHom k N hn p).ker=regularUnits C p.val := by
  let R := (C).presheaf.stalk p.val
  let _ := closed_stalk_dvr k N hn p
  ext u
  change (WithZero.log (Ring.ordFrac R u.val)=0) ↔ ∃ v : Rˣ, Units.map (algebraMap R K).toMonoidHom v=u
  have nn : Ring.ordFrac R u.val≠0 := by simp
  constructor
  · intro h
    have ord : Ring.ordFrac R u.val=1 := by rw [←WithZero.exp_log nn,h,WithZero.exp_zero]
    have ker : u.val∈MonoidHom.mker (Ring.ordFrac R) := ord
    rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at ker
    obtain ⟨v,hv,he⟩ := ker
    obtain ⟨v,rfl⟩ := hv
    exact ⟨v,Units.ext he⟩
  · rintro ⟨v,rfl⟩
    change WithZero.log (Ring.ordFrac R (algebraMap R K v.val))=0
    rw [Ring.ordFrac_of_isUnit v.isUnit,WithZero.log_one]

/-- The intrinsic Cartier stalk at a closed point of the normalization is
canonically measured by the Weil order of the corresponding local equation. -/
def orderEquiv (p : closedPoints C) : Fiber C p.val ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq (order_kernel k N hn p).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (order_surjective k N hn p))

@[simp] theorem orderEquiv_equation (p : closedPoints C) (u : Kˣ) :
    orderEquiv k N hn p (equation C p.val u)=orderHom k N hn p u := rfl

/-- Every Weil divisor on the proper model has a genuine rational local
equation around each scheme point. The exception set used to define its
open neighborhood consists of finitely many intrinsic closed points. -/
theorem weil_local_equation (D : Weil C) (x : C) :
    ∃ (U : (C).Opens) (u : Kˣ), x∈U ∧ ∀ p : closedPoints C, p.val∈U →
      principal k N hn (Additive.ofMul u) p=D p := by
  classical
  have sing (p : closedPoints C) : IsClosed ({p.val}:Set C) := p.property
  have omitOpen (d : Weil C) : IsOpen (((Subtype.val '' (d.support : Set (closedPoints C))) : Set C)ᶜ) := by
    rw [isOpen_compl_iff]
    rw [Set.image_eq_iUnion]
    exact d.support.finite_toSet.isClosed_biUnion fun p _ ↦ sing p
  have finish (u : Kˣ) (ex : x∉Subtype.val '' ((D-principal k N hn (Additive.ofMul u)).support : Set (closedPoints C))) :
      ∃ (U : (C).Opens) (u : Kˣ), x∈U ∧ ∀ p : closedPoints C, p.val∈U → principal k N hn (Additive.ofMul u) p=D p := by
    let d := D-principal k N hn (Additive.ofMul u)
    refine ⟨⟨_,omitOpen d⟩,u,ex,?_⟩
    intro p hp
    have hd : d p=0 := by
      by_contra ne
      exact hp ⟨p,Finsupp.mem_support_iff.mpr ne,rfl⟩
    exact (sub_eq_zero.mp hd).symm
  by_cases cx : x∈closedPoints C
  · let p : closedPoints C := ⟨x,cx⟩
    obtain ⟨u,hu⟩ := order_surjective k N hn p (Multiplicative.ofAdd (D p))
    have atp : principal k N hn (Additive.ofMul u) p=D p := congrArg Multiplicative.toAdd hu
    apply finish u
    rintro ⟨q,hq,eqn⟩
    have e : q=p := Subtype.ext eqn
    have hh := Finsupp.mem_support_iff.mp hq
    rw [e,Finsupp.sub_apply,atp,sub_self] at hh
    exact hh rfl
  · apply finish 1
    rintro ⟨p,_,hp⟩
    exact cx (hp ▸ p.property)


theorem point_closed_or_generic (x : C) : x∈closedPoints C ∨ x=genericPoint C := by
  let _ := BinaryProj.model_proper k N hn
  let _ : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (modelToConstants k N hn)
  have aux (R : CommRingCat) [IsDedekindDomain R] (j : Spec R ⟶ C) [IsOpenImmersion j] (p : Spec R) :
      j p∈closedPoints C ∨ j p=genericPoint C := by
    change PrimeSpectrum R at p
    by_cases bot : p.asIdeal=⊥
    · right
      have e : p=genericPoint (Spec R) := by rw [genericPoint_eq_bot_of_affine];exact PrimeSpectrum.ext bot
      rw [e,genericPoint_eq_of_isOpenImmersion]
    · left
      change p ∈ j ⁻¹' closedPoints C
      rw [j.isOpenEmbedding.preimage_closedPoints]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (HeightOneSpectrum.mk p.asIdeal p.isPrime bot).isMaximal
  let a := parameter k N hn
  let h := parameter_transcendental k N hn
  obtain ⟨p,rfl⟩ | ⟨p,rfl⟩ := OpenDiagram.twoOpen_range (overlapOpen k a (parameter_ne_zero k N hn)) (reciprocalOpen k a (parameter_ne_zero k N hn)) x
  · let _ : IsDedekindDomain (normalizedLine k a) := chart_dedekind k N hn a h
    exact @aux (.of (normalizedLine k a)) (chart_dedekind k N hn a h) (firstOpen k a (parameter_ne_zero k N hn)) (inferInstanceAs (IsOpenImmersion (firstOpen k a (parameter_ne_zero k N hn)))) p
  · let _ : IsDedekindDomain (normalizedLine k a⁻¹) := chart_dedekind k N hn _ fun t ↦ h (IsAlgebraic.inv_iff.mp t)
    exact @aux (.of (normalizedLine k a⁻¹)) inferInstance (secondOpen k a (parameter_ne_zero k N hn)) (inferInstanceAs (IsOpenImmersion (secondOpen k a (parameter_ne_zero k N hn)))) p

theorem generic_regularUnits : regularUnits X (genericPoint X)=⊤ := by
  apply top_unique
  intro u _
  refine ⟨u,Units.ext ?_⟩
  change X.presheaf.stalkSpecializes (specializes_refl (genericPoint X)) u.val = u.val
  rw [TopCat.Presheaf.stalkSpecializes_refl];rfl

theorem generic_fiber_subsingleton : Subsingleton (Fiber X (genericPoint X)) := by
  change Subsingleton (X.functionFieldˣ ⧸ regularUnits X (genericPoint X))
  rw [generic_regularUnits]
  exact QuotientGroup.subsingleton_quotient_top

variable {X} in
/-- Locally given by a nonzero rational function on every open chart. -/
def LocallyRepresented (t : ∀ x : X, Fiber X x) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (u : X.functionFieldˣ), x∈U ∧ ∀ y∈U, t y=equation X y u

/-- The group of actual global Cartier divisors of the integral scheme. -/
def divisors : Subgroup (∀ x : X, Fiber X x) where
  carrier := {t | LocallyRepresented t}
  one_mem' _ := ⟨⊤,1,trivial,fun y _ ↦ (map_one (equation X y)).symm⟩
  mul_mem' {f g} hf hg x := by
    obtain ⟨U,u,ux,eu⟩ := hf x
    obtain ⟨V,v,vx,ev⟩ := hg x
    exact ⟨U⊓V,u*v,⟨ux,vx⟩,fun y hy ↦ (congrArg₂ (·*·) (eu y hy.1) (ev y hy.2)).trans (map_mul _ _ _).symm⟩
  inv_mem' {f} hf x := by
    obtain ⟨U,u,ux,eu⟩ := hf x
    exact ⟨U,u⁻¹,ux,fun y hy ↦ (congrArg Inv.inv (eu y hy)).trans (map_inv _ _).symm⟩

/-- This group uses exactly the sections of the Cartier divisor sheaf over
the whole scheme. -/
def globalSectionsEquiv : divisors X ≃ (sheaf X).obj.obj (op ⊤) where
  toFun t := ⟨fun x ↦ t.val x.val,fun x ↦ by
    obtain ⟨U,u,ux,eqn⟩ := t.property x.val
    exact ⟨U,ux,homOfLE le_top,u,fun y ↦ eqn y.val y.property⟩⟩
  invFun f := ⟨fun x ↦ f.val ⟨x,trivial⟩,fun x ↦ by
    obtain ⟨U,ux,i,u,eqn⟩ := f.property ⟨x,trivial⟩
    exact ⟨U,u,ux,fun y hy ↦ eqn ⟨y,hy⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def weilValue (D : Weil C) (x : C) : Fiber C x := open Classical in
  if hx : x∈closedPoints C then (orderEquiv k N hn ⟨x,hx⟩).symm (Multiplicative.ofAdd (D ⟨x,hx⟩)) else 1

private theorem weilValue_closed (D : Weil C) (p : closedPoints C) :
    weilValue k N hn D p.val=(orderEquiv k N hn p).symm (Multiplicative.ofAdd (D p)) := by
  simp [weilValue,p.property]

theorem weilValue_local (D : Weil C) : LocallyRepresented (weilValue k N hn D) := by
  intro x
  obtain ⟨U,u,hx,represent⟩ := weil_local_equation k N hn D x
  refine ⟨U,u,hx,?_⟩
  intro y hy
  rcases point_closed_or_generic k N hn y with cy|rfl
  · let p : closedPoints C := ⟨y,cy⟩
    change weilValue k N hn D p.val=_
    rw [weilValue_closed]
    apply (orderEquiv k N hn p).injective
    rw [MulEquiv.apply_symm_apply,orderEquiv_equation]
    exact congrArg Multiplicative.ofAdd (represent p hy).symm
  · let _ := generic_fiber_subsingleton C
    exact Subsingleton.elim _ _

/-- The invertible local equations of a Weil divisor on the proper
normalized curve, with no choices of uniformizers in the result. -/
def ofWeil : Multiplicative (Weil C) →* divisors C where
  toFun D := ⟨weilValue k N hn D.toAdd,weilValue_local k N hn D.toAdd⟩
  map_one' := by
    ext x
    rcases point_closed_or_generic k N hn x with cx|rfl
    · change weilValue k N hn 0 (⟨x,cx⟩:closedPoints C).val=1
      rw [weilValue_closed];exact map_one _
    · let _ := generic_fiber_subsingleton C
      exact Subsingleton.elim _ _
  map_mul' f g := by
    ext x
    rcases point_closed_or_generic k N hn x with cx|rfl
    · let p : closedPoints C := ⟨x,cx⟩
      change weilValue k N hn (f.toAdd+g.toAdd) p.val=weilValue k N hn f.toAdd p.val*weilValue k N hn g.toAdd p.val
      rw [weilValue_closed,weilValue_closed,weilValue_closed]
      exact map_mul _ _ _
    · let _ := generic_fiber_subsingleton C
      exact Subsingleton.elim _ _


theorem ofWeil_bijective : Function.Bijective (ofWeil k N hn) := by
  classical
  constructor
  · intro d e eqn
    apply Multiplicative.toAdd.injective
    ext p
    have hp := congrArg (fun v : divisors C ↦ v.val p.val) eqn
    change weilValue k N hn d.toAdd p.val=weilValue k N hn e.toAdd p.val at hp
    rw [weilValue_closed,weilValue_closed] at hp
    exact congrArg Multiplicative.toAdd ((orderEquiv k N hn p).symm.injective hp)
  · intro t
    have loc : LocallyRepresented t.val := t.property
    obtain ⟨U,u,gpu,rep⟩ := loc (genericPoint C)
    let _ : Nonempty U := ⟨⟨_,gpu⟩⟩
    let d := fun p : closedPoints C ↦ (orderEquiv k N hn p (t.val p.val)).toAdd
    have supp : (Function.support d).Finite := by
      refine (((principal k N hn (Additive.ofMul u)).support.finite_toSet).union
        ((finite_complement k N hn U).preimage Subtype.val_injective.injOn)).subset ?_
      intro p non
      by_cases inside : p.val∈U
      · left
        apply Finsupp.mem_support_iff.mpr
        have e := rep p.val inside
        change d p≠0 at non
        dsimp only [d] at non
        rw [e,orderEquiv_equation] at non
        exact non
      · exact Or.inr inside
    let D := Finsupp.ofSupportFinite d supp
    refine ⟨Multiplicative.ofAdd D,Subtype.ext (funext fun x ↦ ?_)⟩
    rcases point_closed_or_generic k N hn x with hx|rfl
    · let p : closedPoints C := ⟨x,hx⟩
      change weilValue k N hn D p.val=t.val p.val
      rw [weilValue_closed]
      exact (orderEquiv k N hn p).symm_apply_apply _
    · let _ := generic_fiber_subsingleton C
      exact Subsingleton.elim _ _

/-- On the actual normalization the group of Weil divisors is the group
of global Cartier divisors, with pointwise order and inverse local equations. -/
def weilEquiv : Multiplicative (Weil C) ≃* divisors C :=
  MulEquiv.ofBijective (ofWeil k N hn) (ofWeil_bijective k N hn)

/-- A single global rational equation defines a principal Cartier divisor. -/
def principalCartier : X.functionFieldˣ →* divisors X where
  toFun u := ⟨fun x ↦ equation X x u,fun _ ↦ ⟨⊤,u,trivial,fun _ _ ↦ rfl⟩⟩
  map_one' := Subtype.ext (funext fun x ↦ map_one (equation X x))
  map_mul' u v := Subtype.ext (funext fun x ↦ map_mul (equation X x) u v)

theorem weilEquiv_principal (u : Kˣ) :
    weilEquiv k N hn (Multiplicative.ofAdd (principal k N hn (Additive.ofMul u)))=principalCartier C u := by
  apply Subtype.ext
  funext x
  rcases point_closed_or_generic k N hn x with hx|rfl
  · let p : closedPoints C := ⟨x,hx⟩
    change weilValue k N hn _ p.val=equation C p.val u
    rw [weilValue_closed]
    apply (orderEquiv k N hn p).injective
    rw [MulEquiv.apply_symm_apply,orderEquiv_equation]
    rfl
  · let _ := generic_fiber_subsingleton C
    exact Subsingleton.elim _ _


/-- A rational equation invertible in one local ring stays invertible at
all points of an open neighborhood; the neighborhood is constructed as
an actual basic open of a section representing the stalk element. -/
theorem isOpen_regular_locus (u : X.functionFieldˣ) : IsOpen {x : X | u∈regularUnits X x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨v,eqn⟩ := hx
  obtain ⟨U,xU,t,gt⟩ := X.presheaf.exists_germ_eq v.val
  let _ : Nonempty U := ⟨⟨x,xU⟩⟩
  have germ : X.germToFunctionField U t=u.val := by
    rw [←X.algebraMap_germ_eq_germToFunctionField xU t,gt]
    exact congrArg Units.val eqn
  have atx : x∈X.basicOpen t := (X.mem_basicOpen t x xU).mpr (gt ▸ v.isUnit)
  refine ⟨X.basicOpen t,?_,(X.basicOpen t).isOpen,atx⟩
  intro y hy
  have yu := X.basicOpen_le t hy
  have un := (X.mem_basicOpen t y yu).mp hy
  obtain ⟨b,hb⟩ := un
  refine ⟨b,Units.ext ?_⟩
  change algebraMap (X.presheaf.stalk y) X.functionField b.val=u.val
  rw [hb,X.algebraMap_germ_eq_germToFunctionField yu t,germ]

/-- The fibers above really are stalks of the Cartier sheaf at every
point of every integral scheme. -/
def stalkEquiv (x : X) : (sheaf X).presheaf.stalk x ≃ Fiber X x :=
  let P := (singleEquation X).sheafify
  Equiv.ofBijective (TopCat.stalkToFiber P x) ⟨by
    apply TopCat.stalkToFiber_injective
    intro U V f hf g hg same
    obtain ⟨A,xA,i,u,fu⟩ := hf ⟨x,U.property⟩
    obtain ⟨B,xB,j,v,gv⟩ := hg ⟨x,V.property⟩
    have eqn : equation X x u=equation X x v := (fu ⟨x,xA⟩).symm.trans (same.trans (gv ⟨x,xB⟩))
    let W : X.Opens := ⟨{y | u⁻¹*v∈regularUnits X y},isOpen_regular_locus X _⟩
    have xW : x∈W := QuotientGroup.eq.mp eqn
    let W' : X.Opens := (A⊓B)⊓W
    let n : OpenNhds x := ⟨W',⟨⟨xA,xB⟩,xW⟩⟩
    let iu : n ⟶ U := homOfLE ((inf_le_left.trans inf_le_left).trans i.le)
    let iv : n ⟶ V := homOfLE ((inf_le_left.trans inf_le_right).trans j.le)
    refine ⟨n,iu,iv,?_⟩
    intro y
    exact (fu ⟨y.val,y.property.1.1⟩).trans ((QuotientGroup.eq.mpr y.property.2).trans (gv ⟨y.val,y.property.1.2⟩).symm),by
    apply TopCat.stalkToFiber_surjective
    intro t
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (regularUnits X x) t
    let U : OpenNhds x := ⟨⊤,trivial⟩
    exact ⟨U,fun y ↦ equation X y.val u,(singleEquation X).sheafifyOf ⟨u,fun _ ↦ rfl⟩,rfl⟩⟩


instance principalRangeNormal : (principalCartier X).range.Normal :=
  by exact ⟨fun a ha g ↦ by rwa [mul_comm g a, mul_assoc, mul_inv_cancel, mul_one]⟩

abbrev Classes :=  (divisors X) ⧸ (principalCartier X).range

def toCartierClass : Weil C →+ Additive (Classes C) :=
  (QuotientGroup.mk' (principalCartier C).range).toAdditive.comp (weilEquiv k N hn).toAdditive.toAddMonoidHom

theorem toCartierClass_surjective : Function.Surjective (toCartierClass k N hn) := by
  intro t
  obtain ⟨q,hq⟩ := QuotientGroup.mk'_surjective (principalCartier C).range t.toMul
  obtain ⟨d,rfl⟩ := (weilEquiv k N hn).surjective q
  exact ⟨d.toAdd,congrArg Additive.ofMul hq⟩

theorem toCartierClass_kernel : (toCartierClass k N hn).ker=(principal k N hn).range := by
  ext d
  change QuotientGroup.mk' (principalCartier C).range (weilEquiv k N hn (Multiplicative.ofAdd d))=1 ↔ _
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨Additive.ofMul u,?_⟩
    exact congrArg Multiplicative.toAdd ((weilEquiv k N hn).injective ((weilEquiv_principal k N hn u).trans hu))
  · rintro ⟨u,rfl⟩
    exact ⟨u.toMul,(weilEquiv_principal k N hn u.toMul).symm⟩

/-- The divisor-class group of the actual proper normalization is
canonically its Cartier class group, with its genuine quotient sheaf. -/
def classEquiv : (Weil C ⧸ (principal k N hn).range) ≃+ Additive (Classes C) :=
  (QuotientAddGroup.quotientAddEquivOfEq (toCartierClass_kernel k N hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (toCartierClass_surjective k N hn))

end OggCES.J0.CurveCartier
