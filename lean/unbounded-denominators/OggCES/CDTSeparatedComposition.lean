module

public import OggCES.CDTExtrapolation
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! Products in disjoint variables and their simultaneous change of parameters. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset Finsupp MvPowerSeries
variable {R : Type*} [CommRing R] {d : ℕ}

def inCoordinate (s : Fin d) : PowerSeries R →ₐ[R] MvPowerSeries (Fin d) R :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.X s)

theorem inCoordinate_apply (s : Fin d) (f : PowerSeries R) :
    inCoordinate s f = PowerSeries.subst (X s) f :=
  congrFun (PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X s)) f

theorem product_coordinates (g : Fin d → PowerSeries R) (v : Fin d →₀ ℕ) :
    coeff v (∏ s, inCoordinate s (g s)) = ∏ s, (g s).coeff (v s) := by
  classical
  let L : Fin d →₀ (Fin d →₀ ℕ) := equivFunOnFinite.symm fun s ↦ single s (v s)
  have Ls (s : Fin d) : L s = single s (v s) := rfl
  have c (s : Fin d) (e : Fin d →₀ ℕ) :
      coeff e (inCoordinate s (g s)) = if e = single s (e s) then (g s).coeff (e s) else 0 :=
    (congrArg (coeff e) (inCoordinate_apply s _)).trans (PowerSeries.coeff_subst_single s (g s) e)
  have member : L ∈ univ.finsuppAntidiag v := by
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    ext s
    simp [Ls]
  rw [coeff_prod, Finset.sum_eq_single L]
  · simp [Ls, c]
  · intro l hl ne
    obtain ⟨sumv, _⟩ := mem_finsuppAntidiag.mp hl
    have bad : ∃ s, l s ≠ single s (l s s) := by
      by_contra! good
      apply ne
      ext s a
      have eqv : v s = l s s := by
        rw [← sumv, finsetSum_apply]
        conv_lhs => arg 2; ext t; rw [good t]
        simp [single_apply]
      rw [Ls, eqv, ← good]
    obtain ⟨s, hs⟩ := bad
    exact Finset.prod_eq_zero (mem_univ s) (by simp [c, hs])
  · exact fun h ↦ (h member).elim

theorem split_as_product {I : Type*} (f : I → PowerSeries R) (i : Fin d → I) :
    splitSeries f i = ∏ s, inCoordinate s (f (i s)) := by
  ext v
  exact (product_coordinates (fun s ↦ f (i s)) v).symm

theorem coordinate_compose (u f : PowerSeries R) (s : Fin d) :
    subst (fun t ↦ X t * inCoordinate t u) (inCoordinate s f) =
      inCoordinate s (PowerSeries.subst (PowerSeries.X * u) f) := by
  let a : Fin d → MvPowerSeries (Fin d) R := fun t ↦ X t * inCoordinate t u
  have ha : HasSubst a := diagonal_hasSubst _
  have hu : PowerSeries.HasSubst (PowerSeries.X * u) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [inCoordinate_apply s f, inCoordinate_apply s (PowerSeries.subst _ _), PowerSeries.subst_def (X s) f]
  rw [MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X s).const ha,
    PowerSeries.subst_comp_subst_apply hu (PowerSeries.HasSubst.X s)]
  simp only [← coe_substAlgHom ha, substAlgHom_X, ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X s),
    map_mul, PowerSeries.substAlgHom_X]
  rfl

/-- The formal transform of the auxiliary function is the sum of the same
columns after composition and multiplication by the analytic multiplier. -/
theorem transform_columns {I : Type*} [Fintype I] (c : (Fin d → I) → R)
    (f : I → PowerSeries R) (u h : PowerSeries R) :
    subst (fun t ↦ X t * inCoordinate t u) (∑ i, c i • splitSeries f i) * (∏ s : Fin d, inCoordinate s h) =
      ∑ i, c i • splitSeries (fun j ↦ PowerSeries.subst (PowerSeries.X * u) (f j) * h) i := by
  let a : Fin d → MvPowerSeries (Fin d) R := fun t ↦ X t * inCoordinate t u
  have ha : HasSubst a := diagonal_hasSubst _
  rw [← coe_substAlgHom (R := R) ha]
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_mul_assoc, split_as_product, map_prod, map_mul, prod_mul_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro s _
  simpa only [coe_substAlgHom, a] using coordinate_compose u (f (i s)) s

end OggCES.CDT
