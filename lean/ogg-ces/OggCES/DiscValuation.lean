import OggCES.TateJDisk
import OggCES.ValuationCenter
import Mathlib.Order.Filter.Germ.Basic

/-! The closed point associated to a meromorphic germ on the Tate j-disc,
for the affine normalization of a finite separable function field. -/

section
noncomputable section

namespace OggCES.J0.DiscCenter

open Filter WithZero IsDedekindDomain
open scoped Topology Polynomial RatFunc

variable {L : Type*} [NontriviallyNormedField L]

/-- Meromorphic germs on a punctured neighbourhood of a point. -/
def germs (β : L) : Subring (Germ (𝓝[≠] β) L) where
  carrier := {g | ∃ F : L → L, MeromorphicAt F β ∧ (F : Germ (𝓝[≠] β) L) = g}
  zero_mem' := ⟨0,MeromorphicAt.const 0 β,rfl⟩
  one_mem' := ⟨1,MeromorphicAt.const 1 β,rfl⟩
  add_mem' := by rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩; exact ⟨F+G,hF.add hG,rfl⟩
  mul_mem' := by rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩; exact ⟨F*G,hF.mul hG,rfl⟩
  neg_mem' := by rintro _ ⟨F,hF,rfl⟩; exact ⟨-F,hF.neg,rfl⟩

def germOf (β : L) (F : L → L) (hF : MeromorphicAt F β) : germs β := ⟨F,F,hF,rfl⟩

/-- A nonzero meromorphic germ is invertible on a punctured neighbourhood. -/
noncomputable instance (β : L) : Field (germs β) := by
  apply Field.ofIsUnitOrEqZero
  rintro ⟨_,F,hF,rfl⟩
  by_cases h : meromorphicOrderAt F β = ⊤
  · right
    apply Subtype.ext
    exact Germ.coe_eq.mpr (meromorphicOrderAt_eq_top_iff.mp h)
  · left
    apply isUnit_iff_exists_inv.mpr
    refine ⟨germOf β F⁻¹ hF.inv, Subtype.ext ?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards [(meromorphicOrderAt_ne_top_iff_eventually_ne_zero hF).mp h] with z hz
    exact mul_inv_cancel₀ hz

def germOrder (β : L) (g : Germ (𝓝[≠] β) L) : WithTop ℤ :=
  g.liftOn (fun F ↦ meromorphicOrderAt F β) (fun _ _ e ↦ meromorphicOrderAt_congr e)

def expNegOrder (o : WithTop ℤ) : ℤᵐ⁰ :=
  o.recTopCoe 0 (fun n ↦ exp (-n))

@[simp] theorem expNegOrder_top : expNegOrder ⊤ = 0 := rfl
@[simp] theorem expNegOrder_coe (n : ℤ) : expNegOrder n = exp (-n) := rfl

theorem expNegOrder_add (a b : WithTop ℤ) : expNegOrder (a+b) = expNegOrder a * expNegOrder b := by
  cases a <;> cases b <;> simp [← WithTop.coe_add, exp_add, add_comm]

theorem expNegOrder_anti : Antitone expNegOrder := by
  intro a b h
  cases a <;> cases b <;> simp_all
  simpa only [exp_neg] using (exp_le_exp.mpr (neg_le_neg h))

/-- Normalized order of an actual meromorphic germ, as a multiplicative valuation. -/
def germValuation (β : L) : Valuation (germs β) ℤᵐ⁰ where
  toFun g := expNegOrder (germOrder β g.val)
  map_zero' := by
    classical
    change expNegOrder (meromorphicOrderAt (fun _ : L ↦ (0 : L)) β) = 0
    rw [meromorphicOrderAt_const]
    simp
  map_one' := by
    classical
    change expNegOrder (meromorphicOrderAt (fun _ : L ↦ (1 : L)) β) = 1
    rw [meromorphicOrderAt_const]
    simp only [one_ne_zero, ite_false,← WithTop.coe_zero, expNegOrder_coe,neg_zero,exp_zero]
  map_mul' := by
    rintro ⟨_,F,hF,rfl⟩ ⟨_,G,hG,rfl⟩
    change expNegOrder (meromorphicOrderAt (F*G) β) = _
    rw [meromorphicOrderAt_mul hF hG,expNegOrder_add]
    rfl
  map_add_le_max' := by
    rintro ⟨_,F,hF,rfl⟩ ⟨_,G,hG,rfl⟩
    change expNegOrder (meromorphicOrderAt (F+G) β) ≤ max (expNegOrder (meromorphicOrderAt F β)) (expNegOrder (meromorphicOrderAt G β))
    simpa only [expNegOrder_anti.map_min] using expNegOrder_anti (meromorphicOrderAt_add hF hG)

theorem germValuation_apply (β : L) (F : L → L) (hF : MeromorphicAt F β) :
    germValuation β (germOf β F hF) = expNegOrder (meromorphicOrderAt F β) := rfl

variable [CompleteSpace L] [IsUltrametricDist L] [CharZero L]

/-- An actual realization of the function field in meromorphic germs at β
sends the j-coordinate to the Tate j-series. Its normalized order is exactly
the valuation of one closed point on the normalized j-line. -/
theorem center_of_tate_germs (K : Type*) [Field K] [Algebra L[X] K] [Algebra L⟮X⟯ K]
    [IsScalarTower L[X] L⟮X⟯ K] [FunctionField L K] [Algebra.IsSeparable L⟮X⟯ K]
    (β : L) (nz : β ≠ 0) (disc : ‖β‖ < 1) (ρ : K →+* germs β)
    (constant : ∀ a : L, (ρ (algebraMap L[X] K (Polynomial.C a))).val =
      ((fun _ : L ↦ a) : Germ (𝓝[≠] β) L))
    (coordinate : (ρ (algebraMap L[X] K Polynomial.X)).val =
      ((TateJ.j : L → L) : Germ (𝓝[≠] β) L)) :
    ∃! p : HeightOneSpectrum (FunctionField.ringOfIntegers L K),
      (germValuation β).comap ρ = p.valuation K := by
  classical
  let c := TateJ.j β
  apply center_on_normalized_line L K _ _ c
  · have sub : (ρ (algebraMap L[X] K (Polynomial.X - Polynomial.C c))).val =
        ((fun q ↦ TateJ.j q - c) : Germ (𝓝[≠] β) L) := by
      rw [map_sub, map_sub]
      change (ρ (algebraMap L[X] K Polynomial.X)).val - (ρ (algebraMap L[X] K (Polynomial.C c))).val = _
      rw [coordinate,constant]
      rfl
    change expNegOrder (germOrder β (ρ (algebraMap L[X] K (Polynomial.X - Polynomial.C c))).val) = _
    rw [sub]
    change expNegOrder (meromorphicOrderAt ((fun x : L ↦ x-c) ∘ TateJ.j) β) = _
    rw [TateJ.order_comp_j _ nz disc, meromorphicOrderAt_id_sub_const]
    rfl
  · intro a
    change expNegOrder (germOrder β (ρ (algebraMap L[X] K (Polynomial.C a))).val) ≤ _
    rw [constant]
    change expNegOrder (meromorphicOrderAt (fun _ : L ↦ a) β) ≤ 1
    rw [meromorphicOrderAt_const]
    split <;> simp [← WithTop.coe_zero]

/-- Once the field has been realized in the disc, divisibility of the
divisor on the normalized affine curve implies divisibility of the analytic
order at β for that same function. -/
theorem disc_order_dvd (K : Type*) [Field K] [Algebra L[X] K] [Algebra L⟮X⟯ K]
    [IsScalarTower L[X] L⟮X⟯ K] [FunctionField L K] [Algebra.IsSeparable L⟮X⟯ K]
    (β : L) (nz : β ≠ 0) (disc : ‖β‖ < 1) (ρ : K →+* germs β)
    (constant : ∀ a : L, (ρ (algebraMap L[X] K (Polynomial.C a))).val =
      ((fun _ : L ↦ a) : Germ (𝓝[≠] β) L))
    (coordinate : (ρ (algebraMap L[X] K Polynomial.X)).val = ((TateJ.j : L → L) : Germ (𝓝[≠] β) L))
    (x : K) (F : L → L) (hF : MeromorphicAt F β) (rep : ρ x = germOf β F hF)
    (n : ℕ) (divisor : ∀ p : HeightOneSpectrum (FunctionField.ringOfIntegers L K),
      (n : ℤ) ∣ -log (p.valuation K x)) :
    (n : ℤ) ∣ (meromorphicOrderAt F β).untop₀ := by
  obtain ⟨p,eqn,_⟩ := center_of_tate_germs K β nz disc ρ constant coordinate
  have e := congrArg (fun v : Valuation K ℤᵐ⁰ ↦ v x) eqn
  change germValuation β (ρ x) = p.valuation K x at e
  rw [rep, germValuation_apply] at e
  have d := divisor p
  rw [← e] at d
  cases ho : meromorphicOrderAt F β with
  | top => simp
  | coe i => simpa [ho] using d

end OggCES.J0.DiscCenter
