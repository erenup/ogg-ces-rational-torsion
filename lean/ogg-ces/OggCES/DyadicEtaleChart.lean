import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-! # Integral étale charts for dyadic quadratic covers -/

noncomputable section
namespace OggCES.DyadicEtaleChart
open Polynomial
variable {R : Type*} [CommRing R]

/-- The Artin–Schreier equation obtained from a square root of 1 + 4w. -/
def equation (w : R) : R[X] := X^2 + (X - C w)

private theorem lower_degree (w : R) : (X - C w).degree < ((2 : ℕ) : WithBot ℕ) :=
  (degree_sub_le _ _).trans_lt (max_lt (degree_X_le.trans_lt (by decide : (1 : WithBot ℕ) < (2 : ℕ)))
    (degree_C_le.trans_lt (by decide : (0 : WithBot ℕ) < (2 : ℕ))))

theorem monic (w : R) : (equation w).Monic := monic_X_pow_add (lower_degree w)

private def pair (w : R) (h : IsUnit (1 + 4*w)) : StandardEtalePair R where
  f := equation w
  monic_f := monic w
  g := 1
  cond := by
    let b : R := ↑h.unit⁻¹
    refine ⟨(2*X+1) * C b, -4 * C b, 0, ?_⟩
    have der : derivative (equation w) = 2*X+1 := by
      simp [equation]
      ring
    calc
      _ = C (1 + 4*w) * C b := by
        rw [der]
        simp only [equation, map_add, map_one, map_mul, map_ofNat]
        ring
      _ = 1^0 := by rw [← C_mul, h.mul_val_inv, C_1, pow_zero]

private def presentation (w : R) (h : IsUnit (1 + 4*w)) :
    StandardEtalePresentation R (AdjoinRoot (equation w)) where
  __ := pair w h
  x := AdjoinRoot.root (equation w)
  hasMap := ⟨by change aeval _ (equation w) = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
    by change IsUnit (aeval _ 1); rw [map_one]; exact isUnit_one⟩
  lift_bijective := by
    let P := pair w h
    have hr : P.HasMap (AdjoinRoot.root (equation w)) :=
      ⟨by change aeval _ (equation w) = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
       by change IsUnit (aeval _ 1); rw [map_one]; exact isUnit_one⟩
    let ψ : AdjoinRoot (equation w) →ₐ[R] P.Ring :=
      AdjoinRoot.liftAlgHom (equation w) (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
    have hψ : ψ (AdjoinRoot.root (equation w)) = P.X :=
      AdjoinRoot.liftAlgHom_root (equation w) (Algebra.ofId R P.Ring) P.X _
    have h1 : (P.lift _ hr).comp ψ = AlgHom.id R _ := by
      apply AdjoinRoot.algHom_ext
      exact (congrArg (P.lift _ hr) hψ).trans (P.lift_X _ hr)
    have h2 : ψ.comp (P.lift _ hr) = AlgHom.id R _ := by
      apply StandardEtalePair.hom_ext
      exact (congrArg ψ (P.lift_X _ hr)).trans hψ
    exact (AlgEquiv.ofAlgHom (P.lift _ hr) ψ h1 h2).bijective

/-- In residue characteristic two the integral model of the cover is finite
étale even though two can be a nonunit. -/
theorem finite_etale (w : R) (h : IsUnit (1+4*w)) :
    Algebra.Etale R (AdjoinRoot (equation w)) ∧ Module.Finite R (AdjoinRoot (equation w)) := by
  let : Algebra.IsStandardEtale R (AdjoinRoot (equation w)) := ⟨⟨presentation w h⟩⟩
  exact ⟨inferInstance, (monic w).finite_adjoinRoot⟩

/-- Each chart is free of rank two over a nonzero base ring. -/
theorem rank_two [Nontrivial R] (w : R) :
    Module.finrank R (AdjoinRoot (equation w)) = 2 := by
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' (monic w)), Fintype.card_fin]
  change (X^2 + (X - C w)).natDegree = 2
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa only [degree_X_pow] using lower_degree w

theorem root_equation (w : R) :
    (AdjoinRoot.root (equation w))^2 + AdjoinRoot.root (equation w) =
      algebraMap R _ w := by
  have hz : aeval (AdjoinRoot.root (equation w)) (equation w) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval (AdjoinRoot.root (equation w)) (X^2 + (X - C w)) = 0 at hz
  rwa [aeval_add, aeval_X_pow, aeval_sub, aeval_X, aeval_C, ← add_sub_assoc, sub_eq_zero] at hz

/-- The chosen integral root recovers the original Kummer square root. -/
theorem kummer_square (w : R) :
    (1 + 2 * AdjoinRoot.root (equation w))^2 = algebraMap R _ (1+4*w) := by
  rw [map_add, map_mul, map_one, map_ofNat, ← root_equation]
  ring

end OggCES.DyadicEtaleChart

