import OggCES.KummerGalois
import OggCES.DivisorCriterion
import Mathlib.FieldTheory.Galois.Infinite

/-! # Rational representatives of invariant divisor classes

At a rational cusp, taking the leading Laurent coefficient normalizes a
function with a specified principal divisor. Over a finite Galois extension
this gives an equivariant lift of a principal-divisor cocycle to a cocycle of
functions. Hilbert 90 then supplies an invariant representative of the class.
-/

section
noncomputable section

namespace OggCES.DivisorDescent

open KummerGalois

variable {K L C D : Type*} [Field K] [Field L] [Field C] [Algebra K L] [Algebra C L]
  [AddCommGroup D] [DistribMulAction Gal(L/K) D]

/-- The geometric principal divisor and its Laurent coordinate at the rational cusp. -/
structure CuspCoordinate (K L C D : Type*) [Field K] [Field L] [Field C]
    [Algebra K L] [Algebra C L] [AddCommGroup D] [DistribMulAction Gal(L/K) D] where
  principal : Additive Lˣ →+ D
  q : L →ₐ[C] LaurentSeries C
  equivariant : ∀ (σ : Gal(L/K)) (f : Lˣ),
    principal (Additive.ofMul (σ • f)) = σ • principal (Additive.ofMul f)
  kernel : ∀ f : Lˣ, principal (Additive.ofMul f) = 0 ↔ ∃ c : C, (f : L) = algebraMap C L c
  coefficients : ∀ σ : Gal(L/K), ∃ τ : C ≃+* C,
    (∀ c, σ (algebraMap C L c) = algebraMap C L (τ c)) ∧
    ∀ f i, (q (σ f)).coeff i = τ ((q f).coeff i)

namespace CuspCoordinate

variable (A : CuspCoordinate K L C D)

theorem normalized_generator {d : D} (h : d ∈ A.principal.range) :
    ∃! f : Lˣ, A.principal (Additive.ofMul f) = d ∧ expansionLC A.q f = 1 := by
  obtain ⟨g,rfl⟩ := h
  let x := g.toMul
  let lc := expansionLC A.q
  have hc : A.principal (Additive.ofMul (lc x)) = 0 := (A.kernel _).2 ⟨_,rfl⟩
  have ediv (a b : Lˣ) : A.principal (Additive.ofMul (a/b)) =
      A.principal (Additive.ofMul a) - A.principal (Additive.ofMul b) := A.principal.map_sub _ _
  have hn : lc (x / lc x) = 1 := by rw [map_div, expansionLC_idempotent, div_self']
  have hd : A.principal (Additive.ofMul (x / lc x)) = A.principal g := by rw [ediv,hc,sub_zero]; rfl
  refine ⟨x / lc x, ⟨hd,hn⟩, ?_⟩
  intro y hy
  obtain ⟨c,eqc⟩ := (A.kernel (y/(x/lc x))).1 (by rw [ediv, hd, hy.1, sub_self])
  have eq := expansionLC_const A.q c eqc
  rw [map_div, hy.2, hn, div_self'] at eq
  exact div_eq_one.mp eq.symm

@[instance_reducible] private def unitsGaloisAction (k e : Type*) [Field k] [Field e] [Algebra k e] :
    MulDistribMulAction Gal(e/k) eˣ := inferInstance

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1500000 in
/-- A cocycle trivial on the subgroup fixing a finite normal subextension
descends to that subextension, so finite Hilbert 90 applies there. -/
theorem hilbert90_of_finite_restriction [IsGalois K L] (E : IntermediateField K L)
    [FiniteDimensional K E] [Normal K E] (f : Gal(L/K) → Lˣ)
    (coc : groupCohomology.IsMulCocycle₁ f)
    (triv : ∀ σ, AlgEquiv.restrictNormalHom E σ = 1 → f σ = 1) :
    groupCohomology.IsMulCoboundary₁ f := by
  let : MulDistribMulAction Gal(E/K) Eˣ := unitsGaloisAction K E
  let act : Gal(E/K) → Eˣ → Eˣ := (unitsGaloisAction K E).smul
  let res : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have same {σ τ : Gal(L/K)} (eq : res σ = res τ) : f σ = f τ := by
    have k : res (τ⁻¹*σ) = 1 := by rw [map_mul,map_inv,eq,inv_mul_cancel]
    simpa only [mul_inv_cancel_left,triv _ k,smul_one,one_mul] using coc τ (τ⁻¹*σ)
  have mem (σ : Gal(L/K)) : (f σ : L) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    intro κ hk
    have k : res κ = 1 := (show κ ∈ res.ker from E.restrictNormalHom_ker.symm ▸ hk)
    have eq := coc κ σ
    rw [same (σ := κ*σ) (τ := σ) (by rw [map_mul,k,one_mul]), triv κ k,mul_one] at eq
    exact congrArg Units.val eq.symm
  let inc : Eˣ →* Lˣ := Units.map (algebraMap E L).toMonoidHom
  have inj : Function.Injective inc := fun _ _ h ↦
    Units.ext ((algebraMap E L).injective (congrArg Units.val h))
  have eqv (σ : Gal(L/K)) (w : Eˣ) : inc (act (res σ) w) = σ • inc w :=
    Units.ext (σ.restrictNormal_commutes E (w : E))
  choose sec hsec using (AlgEquiv.restrictNormalHom_surjective L :
    Function.Surjective res)
  let fe (t : Gal(E/K)) : Eˣ := Units.mk0 (⟨(f (sec t) : L),mem (sec t)⟩ : E)
    (fun h ↦ (f _).ne_zero (congrArg Subtype.val h))
  have val (t : Gal(E/K)) : inc (fe t) = f (sec t) := Units.ext rfl
  have val' (σ : Gal(L/K)) : inc (fe (res σ)) = f σ := (val _).trans (same (hsec _))
  have ce : groupCohomology.IsMulCocycle₁ fe := by
    intro s t
    apply inj
    have e := coc (sec s) (sec t)
    rw [← val' (sec s*sec t),map_mul,hsec s,hsec t] at e
    have hact : inc (act s (fe t)) = sec s • f (sec t) := by
      calc
        inc (act s (fe t)) = inc (act (res (sec s)) (fe t)) := by rw [hsec]
        _ = sec s • inc (fe t) := eqv (sec s) (fe t)
        _ = sec s • f (sec t) := congrArg (sec s • ·) (val t)
    change inc (fe (s * t)) = inc (act s (fe t) * fe s)
    rw [map_mul, hact, val s]
    exact e
  obtain ⟨w,hw⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units fe ce
  refine ⟨inc w,fun σ ↦ ?_⟩
  calc
    _ = inc (act (res σ) w / w) := by rw [map_div,eqv]
    _ = f σ := by
      have he : act (res σ) w / w = fe (res σ) := hw (res σ)
      exact (congrArg inc he).trans (val' σ)

/-- A Galois-invariant divisor class admits an invariant representative.
The input tests invariance as principality of each conjugate difference. -/
private theorem invariant_representative_of_coboundary (d : D)
    (h : ∀ σ : Gal(L/K), σ • d - d ∈ A.principal.range)
    (h90 : ∀ f : Gal(L/K) → Lˣ, groupCohomology.IsMulCocycle₁ f →
      (∀ σ, σ • d = d → f σ = 1) → groupCohomology.IsMulCoboundary₁ f) :
    ∃ e : D, (∀ σ : Gal(L/K), σ • e = e) ∧
      QuotientAddGroup.mk' A.principal.range e = QuotientAddGroup.mk' A.principal.range d := by
  choose f hf hu using fun σ ↦ A.normalized_generator (h σ)
  have hl (σ : Gal(L/K)) (x : Lˣ) : expansionLC A.q (σ • x) = σ • expansionLC A.q x := by
    obtain ⟨τ,hc,hq⟩ := A.coefficients σ
    exact expansionLC_equivariant A.q σ.toRingEquiv τ hc hq x
  have coc : groupCohomology.IsMulCocycle₁ f := by
    intro σ τ
    apply Eq.symm
    apply hu
    refine ⟨?_, by rw [map_mul, hl, (hf _).2, (hf _).2, smul_one, one_mul]⟩
    change A.principal (Additive.ofMul (σ • f τ) + Additive.ofMul (f σ)) = _
    rw [map_add, A.equivariant, (hf _).1, (hf _).1, smul_sub, mul_smul]
    abel
  have trivial (σ : Gal(L/K)) (hσ : σ • d = d) : f σ = 1 := by
    apply Eq.symm
    apply hu
    simp [hσ]
  obtain ⟨g,hg⟩ := h90 f coc trivial
  refine ⟨d - A.principal (Additive.ofMul g), ?_, ?_⟩
  · intro σ
    have eq := (hf σ).1
    rw [← hg σ] at eq
    change A.principal (Additive.ofMul (σ • g) - Additive.ofMul g) = _ at eq
    rw [map_sub, A.equivariant] at eq
    rw [smul_sub]
    calc
      _ = (σ • d - d) - (σ • A.principal (Additive.ofMul g) - A.principal (Additive.ofMul g))
          + (d - A.principal (Additive.ofMul g)) := by abel
      _ = _ := by rw [eq, sub_self, zero_add]
  · have hz : QuotientAddGroup.mk' A.principal.range (A.principal (Additive.ofMul g)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨_,rfl⟩
    rw [map_sub,hz,sub_zero]

/-- Finite Hilbert 90 gives an invariant representative over finite extensions. -/
theorem exists_invariant_representative [FiniteDimensional K L] (d : D)
    (h : ∀ σ : Gal(L/K), σ • d - d ∈ A.principal.range) :
    ∃ e : D, (∀ σ : Gal(L/K), σ • e = e) ∧
      QuotientAddGroup.mk' A.principal.range e = QuotientAddGroup.mk' A.principal.range d :=
  A.invariant_representative_of_coboundary d h (fun f coc _ ↦
    groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f coc)

open scoped Topology in
/-- For an arbitrary Galois extension, an open stabilizer at d gives a
finite normal field of definition for the normalized cocycle. -/
theorem exists_invariant_representative_of_open_stabilizer [IsGalois K L] (d : D)
    (smooth : {σ : Gal(L/K) | σ • d = d} ∈ 𝓝 1)
    (h : ∀ σ : Gal(L/K), σ • d - d ∈ A.principal.range) :
    ∃ e : D, (∀ σ : Gal(L/K), σ • e = e) ∧
      QuotientAddGroup.mk' A.principal.range e = QuotientAddGroup.mk' A.principal.range d := by
  obtain ⟨E,fd,norm,fix⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp smooth
  refine A.invariant_representative_of_coboundary d h (fun f coc triv ↦ ?_)
  apply hilbert90_of_finite_restriction E f coc
  intro σ hσ
  apply triv σ
  exact fix (E.restrictNormalHom_ker ▸ (show σ ∈ (AlgEquiv.restrictNormalHom E).ker from hσ))

/-- An invariant principal divisor is the divisor of a function in the base field. -/
theorem invariant_principal [IsGalois K L] (d : D)
    (hd : ∀ σ : Gal(L/K), σ • d = d) (h : d ∈ A.principal.range) :
    ∃ g : Kˣ, A.principal (Additive.ofMul (Units.map (algebraMap K L).toMonoidHom g)) = d := by
  obtain ⟨f,hf,hu⟩ := A.normalized_generator h
  have fixed (σ : Gal(L/K)) : σ • f = f := by
    apply hu
    obtain ⟨τ,hc,hq⟩ := A.coefficients σ
    refine ⟨by rw [A.equivariant,hf.1,hd], ?_⟩
    rw [show expansionLC A.q (σ • f) = σ • expansionLC A.q f from
      expansionLC_equivariant A.q σ.toRingEquiv τ hc hq f, hf.2, smul_one]
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (f : L)).mpr <| by
    exact fun σ ↦ congrArg Units.val (fixed σ)
  have ha0 : a ≠ 0 := fun eq ↦ f.ne_zero (by simpa [eq] using ha.symm)
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [show Units.map (algebraMap K L).toMonoidHom (Units.mk0 a ha0) = f from Units.ext ha]
  exact hf.1

/-- Galois-fixed geometric divisors. -/
def fixedDivisors (K L D : Type*) [Field K] [Field L] [Algebra K L] [AddCommGroup D]
    [DistribMulAction Gal(L/K) D] : AddSubgroup D where
  carrier := {d | ∀ σ : Gal(L/K), σ • d = d}
  zero_mem' _ := smul_zero _
  add_mem' ha hb σ := by rw [smul_add,ha σ,hb σ]
  neg_mem' ha σ := by rw [smul_neg,ha σ]

/-- Conjugation on the divisor class group, induced by the action on divisors. -/
def conjugateClass (σ : Gal(L/K)) : D ⧸ A.principal.range →+ D ⧸ A.principal.range :=
  let act : D →+ D := { toFun := fun d ↦ σ • d, map_zero' := smul_zero σ, map_add' := smul_add σ }
  QuotientAddGroup.map _ _ act (by
    rintro d ⟨f,rfl⟩
    exact ⟨Additive.ofMul (σ • f.toMul),A.equivariant σ f.toMul⟩)

@[simp] theorem conjugateClass_mk (σ : Gal(L/K)) (d : D) :
    A.conjugateClass σ (QuotientAddGroup.mk' A.principal.range d) =
      QuotientAddGroup.mk' A.principal.range (σ • d) := rfl

/-- The induced Galois action on geometric divisor classes. -/
@[instance_reducible] def classAction : DistribMulAction Gal(L/K) (D ⧸ A.principal.range) where
  smul σ x := A.conjugateClass σ x
  one_smul x := by
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective A.principal.range x
    exact congrArg (QuotientAddGroup.mk' A.principal.range) (one_smul Gal(L/K) d)
  mul_smul σ τ x := by
    obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective A.principal.range x
    exact congrArg (QuotientAddGroup.mk' A.principal.range) (mul_smul σ τ d)
  smul_zero σ := map_zero (A.conjugateClass σ)
  smul_add σ := map_add (A.conjugateClass σ)

/-- The fixed subgroup for conjugation on the geometric class group. -/
def fixedClasses : AddSubgroup (D ⧸ A.principal.range) :=
  @fixedDivisors K L _ _ _ _ _ A.classAction

/-- The divisor of a function from K, viewed as a Galois-fixed divisor. -/
def basePrincipal : Additive Kˣ →+ fixedDivisors K L D :=
  let t := Units.map (algebraMap K L).toMonoidHom
  (A.principal.comp (MonoidHom.toAdditive t)).codRestrict _ (fun f σ ↦ by
    change σ • A.principal (Additive.ofMul (t f.toMul)) = _
    rw [← A.equivariant]
    have eq : σ • t f.toMul = t f.toMul := Units.ext (σ.commutes (f.toMul : K))
    rw [eq]
    rfl)

/-- Map a fixed divisor to its fixed geometric class. -/
def fixedClassOfDivisor : fixedDivisors K L D →+ A.fixedClasses where
  toFun d := ⟨QuotientAddGroup.mk' A.principal.range d.val,fun σ ↦ by
    change QuotientAddGroup.mk' A.principal.range (σ • d.val) = _
    rw [d.property σ]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem basePrincipal_range_eq_ker [IsGalois K L] :
    A.basePrincipal.range = A.fixedClassOfDivisor.ker := by
  ext d
  constructor
  · rintro ⟨f,rfl⟩
    apply Subtype.ext
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
  · intro h
    have eq : QuotientAddGroup.mk' A.principal.range d.val = 0 := congrArg Subtype.val h
    obtain ⟨g,hg⟩ := A.invariant_principal d.val d.property ((QuotientAddGroup.eq_zero_iff _).mp eq)
    exact ⟨Additive.ofMul g, Subtype.ext hg⟩

theorem fixedClassOfDivisor_surjective [FiniteDimensional K L] :
    Function.Surjective A.fixedClassOfDivisor := by
  rintro ⟨c,hc⟩
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective A.principal.range c
  have h (σ : Gal(L/K)) : σ • d-d ∈ A.principal.range :=
    QuotientAddGroup.eq_iff_sub_mem.mp (hc σ)
  obtain ⟨e,he,eq⟩ := A.exists_invariant_representative d h
  exact ⟨⟨e,he⟩,Subtype.ext eq⟩

/-- Fixed divisors modulo principal divisors of base-field functions identify
with the fixed subgroup in the geometric divisor class group. -/
def fixedDivisorClassEquiv [FiniteDimensional K L] [IsGalois K L] :
    (fixedDivisors K L D ⧸ A.basePrincipal.range) ≃+ A.fixedClasses :=
  QuotientAddGroup.liftEquiv _ A.fixedClassOfDivisor_surjective A.basePrincipal_range_eq_ker

@[simp] theorem fixedDivisorClassEquiv_mk [FiniteDimensional K L] [IsGalois K L]
    (d : fixedDivisors K L D) :
    (A.fixedDivisorClassEquiv (QuotientAddGroup.mk' A.basePrincipal.range d)).val =
      QuotientAddGroup.mk' A.principal.range d.val := rfl

open scoped Topology in
/-- For a Galois extension of arbitrary degree, smoothness of the divisor
action gives the same class-group isomorphism by reduction to finite layers. -/
def fixedDivisorClassEquiv_of_open_stabilizers [IsGalois K L]
    (smooth : ∀ d : D, {σ : Gal(L/K) | σ • d = d} ∈ 𝓝 1) :
    (fixedDivisors K L D ⧸ A.basePrincipal.range) ≃+ A.fixedClasses := by
  apply QuotientAddGroup.liftEquiv _ (φ := A.fixedClassOfDivisor) _ A.basePrincipal_range_eq_ker
  rintro ⟨c,hc⟩
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective A.principal.range c
  obtain ⟨e,he,eq⟩ := A.exists_invariant_representative_of_open_stabilizer d (smooth d)
    (fun σ ↦ QuotientAddGroup.eq_iff_sub_mem.mp (hc σ))
  exact ⟨⟨e,he⟩,Subtype.ext eq⟩

end CuspCoordinate
end OggCES.DivisorDescent
