import OggCES.UpstreamFLT.Def_ModularCurve_HeckeTotal
import OggCES.UpstreamHeckeInputs
import OggCES.UpstreamRationalTorsion

/-! The Hecke correspondence on the arithmetic Jacobian from its action on Weil cycles. -/

section
noncomputable section
namespace OggCES.J0.UpstreamModular

open AlgebraicCurve AlgebraicGeometry CompactWeil CompactChart CompactHecke
  NormalizedCharts FourierGalois GlobalTate ModularCurve
set_option backward.isDefEq.respectTransparency false

private theorem transport_mk_value {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A B : IntermediateField k F} (h : A = B)
    {U V Z : Type*} [AddCommGroup U] [AddCommGroup V]
    (classes : Pic0 k B ≃+ U) (cycles : Divisor k B ≃+ V) (u : U → Z) (v : V → Z)
    (square : ∀ d : Divisor.degZero (K := k) (F := B), u (classes (Pic0.mk d)) = v (cycles d.val))
    (d : Divisor.degZero (K := k) (F := A)) :
    u (((pic0FieldTransport h).trans classes) (Pic0.mk d)) = v (((changeDivisors h).trans cycles) d.val) := by
  subst B
  exact square d

private theorem transport_degree_value {k F : Type*} [Field k] [Field F] [Algebra k F]
    {A B : IntermediateField k F} (h : A = B)
    {V : Type*} [AddCommGroup V] (cycles : Divisor k B ≃+ V) (g : V → ℤ)
    (preserves : ∀ d : Divisor k B, g (cycles d) = Divisor.degree d) (d : Divisor k A) :
    g (((changeDivisors h).trans cycles) d) = Divisor.degree d := by
  subst B
  exact preserves d

section
attribute [local instance 2500] OggCES.J0.UpstreamModular.instAlgebraSubtypeLaurentSeriesMemIntermediateFieldField

private theorem normalized_mk_value {k : Type} [Field k] [CharZero k] {n : ℕ} (nz : n ≠ 0)
    (d : Divisor.degZero (K := k) (F := field k n nz)) :
    (pic0Equiv (k := k) nz (Pic0.mk d)).val =
      QuotientAddGroup.mk' (principal k n nz).range (divisorEquiv (k := k) nz d.val) :=
  congrArg (fun c : degreeZeroClasses k n nz ↦ c.val) (pic0Equiv_mk nz d)
end

variable (N : ℕ) [NeZero N]
local notation "hn" => NeZero.ne N

local instance (priority := 999999) barConstants :
    Algebra Constants (modularFunctionFieldBar N) :=
  (modularFunctionFieldBar N).toSubalgebra.algebra
local instance (priority := 999999) barField : Field (modularFunctionFieldBar N) :=
  (modularFunctionFieldBar N).toField
local instance (priority := 999999) geometricModelConstants :
    Algebra Constants (field Constants N hn) := (field Constants N hn).toSubalgebra.algebra
attribute [local instance] CompactChart.fieldAlgebra
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000

/-- A divisor of the geometric modular-function field on the normalized geometric model. -/
def geometricWeil : Divisor Constants (modularFunctionFieldBar N) ≃+ Weil (model Constants N hn) :=
  (changeDivisors (geometric_field Constants N)).trans (divisorEquiv (k := Constants) hn)

theorem jacobianEquiv_mk (d : Divisor.degZero (K := Constants) (F := modularFunctionFieldBar N)) :
    (jacobianEquiv N (Pic0.mk d)).val = QuotientAddGroup.mk' _ (geometricWeil N d.val) :=
  transport_mk_value (geometric_field Constants N) (pic0Equiv hn) (divisorEquiv hn)
    Subtype.val (QuotientAddGroup.mk' _) (normalized_mk_value hn) d

theorem degree_geometricWeil (d : Divisor Constants (modularFunctionFieldBar N)) :
    degree (modelToConstants Constants N hn) (geometricWeil N d) = Divisor.degree d :=
  transport_degree_value (geometric_field Constants N) (divisorEquiv hn) (degree (modelToConstants Constants N hn))
    (divisor_degree (k := Constants) hn) d

/-- Pull a rational divisor to the geometric Fourier field. -/
def baseChangedCycle (d : Weil (model ℚ N hn)) : Divisor Constants (modularFunctionFieldBar N) :=
  (geometricWeil N).symm (pullback Constants N hn d)

theorem fixedPoint_of_cycle (d : Weil (model ℚ N hn)) (hd : degree (modelToConstants ℚ N hn) d = 0) :
    ∃ D : Divisor.degZero (K := Constants) (F := modularFunctionFieldBar N),
      D.val = baseChangedCycle N d ∧ (jacobianEquiv N (Pic0.mk D)).val =
        classPullback N hn (QuotientAddGroup.mk' _ d) := by
  have h : geometricWeil N (baseChangedCycle N d) = pullback Constants N hn d :=
    (geometricWeil N).apply_symm_apply _
  let D : Divisor.degZero (K := Constants) (F := modularFunctionFieldBar N) :=
    ⟨baseChangedCycle N d, (degree_geometricWeil N _).symm.trans
      ((congrArg (degree (modelToConstants Constants N hn)) h).trans ((degree_pullback N hn d).trans hd))⟩
  refine ⟨D, rfl, ?_⟩
  rw [jacobianEquiv_mk, classPullback_mk]
  exact congrArg (QuotientAddGroup.mk' _) h

private theorem equiv_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) (x : A) : e (n • x) = n • e x := map_nsmul e n x

private theorem equiv_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : e 0 = 0 := map_zero e

/-- Scalar action on the FLT Jacobian gives the scalar action needed on
rational classes once the compact Hecke correspondence commutes with base change. -/
theorem primary_of_hecke_comparison {ℓ : ℕ} (hℓ : ℓ.Prime)
    (scalar : ∀ (L : ℕ) [NeZero L] (p : Nat.Primes), ¬ (p : ℕ) ∣ L →
      ∀ (x : rationalJZero L) (k : ℕ), ℓ^k • x.val = 0 →
        heckeOperatorBar L p x.val = ((p : ℕ)+1) • x.val)
    (compatible : ∀ (L : ℕ) [NeZero L] (p : Nat.Primes), ¬ (p : ℕ) ∣ L →
      ∀ x : rationalJZero L,
        (jacobianEquiv L (heckeOperatorBar L p x.val)).val =
          classPullback L (NeZero.ne L) (classOp (Nat.pos_of_ne_zero (NeZero.ne L)) p.2.ne_zero
            (rationalJacobianEquiv L x).val)) :
    RationalLevel.PrimaryHeckeAction ℓ := by
  intro L p hL hp good x k kill
  let : NeZero L := ⟨hL.ne'⟩
  let q : Nat.Primes := ⟨p,hp⟩
  let d := primaryClass hL hℓ.ne_zero x kill
  let u := (rationalJacobianEquiv L).symm d
  have hd : rationalJacobianEquiv L u = d := (rationalJacobianEquiv L).apply_symm_apply d
  have hu : ℓ^k • u = 0 := (rationalJacobianEquiv L).injective (by
    rw [equiv_nsmul, hd, equiv_zero]
    exact Subtype.ext kill)
  have eqn := compatible L q good u
  rw [scalar L q good u k (congrArg Subtype.val hu), equiv_nsmul, hd] at eqn
  apply classPullback_injective L hL.ne'
  change classPullback L hL.ne' (classOp hL hp.ne_zero d.val) = _
  rw [← eqn, map_nsmul]
  exact congrArg (fun a : degreeZeroClasses Constants L hL.ne' ↦ (p+1) • a.val)
    ((rationalJacobianEquiv_pull L u).symm.trans (congrArg (degreeZeroPullback L hL.ne') hd))

end OggCES.J0.UpstreamModular
