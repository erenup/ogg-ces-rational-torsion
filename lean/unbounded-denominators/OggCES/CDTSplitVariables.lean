module

public import OggCES.CDTAuxiliarySeries
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The separated-variable columns of the auxiliary function in CDT §2.1.
Their independence follows by successively testing one coefficient index
at a time. This works for formal series, without specializing series at
nonzero scalars. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT

open Finset
attribute [local instance] Matrix.seminormedAddCommGroup

private theorem separate_two {I J A B R : Type*} [Fintype I] [Fintype J] [CommRing R]
    {f : I → A → R} {g : J → B → R} (hf : LinearIndependent R f) (hg : LinearIndependent R g)
    (c : I → J → R) (hc : ∀ a b, ∑ i, ∑ j, c i j * (f i a * g j b) = 0) :
    ∀ i j, c i j = 0 := by
  have rows (b : B) (i : I) : ∑ j, c i j * g j b = 0 := by
    apply Fintype.linearIndependent_iff.mp hf (fun t ↦ ∑ j, c t j * g j b) _ i
    ext a
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Finset.sum_mul,
      mul_assoc, mul_comm (g _ b)] using hc a b
  intro i j
  apply Fintype.linearIndependent_iff.mp hg (c i) _ j
  ext b
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using rows b i

theorem independent_products {I A R : Type*} [Fintype I] [CommRing R]
    {u : I → A → R} (indep : LinearIndependent R u) (d : ℕ) :
    LinearIndependent R (fun (i : Fin d → I) (a : Fin d → A) ↦ ∏ s, u (i s) (a s)) := by
  induction d with
  | zero =>
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Subsingleton.elim i default]
    simpa using congrFun hc (fun j ↦ Fin.elim0 j)
  | succ d ih =>
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let e := Fin.consEquiv (fun _ : Fin (d+1) ↦ I)
    have h (a : A) (v : Fin d → A) :
        ∑ k : I, ∑ t : Fin d → I, c (Fin.cons k t) *
          (u k a * ∏ s, u (t s) (v s)) = 0 := by
      have he := congrFun hc (Fin.cons a v)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
      rw [← e.sum_comp] at he
      simpa [e, Fintype.sum_prod_type, Fin.prod_univ_succ] using he
    have ans := separate_two indep ih (fun k t ↦ c (Fin.cons k t)) h (i 0) (Fin.tail i)
    simpa using ans

/-- The product of the series in disjoint variables has separated coefficients. -/
def splitSeries {I R : Type*} [CommRing R] {d : ℕ} (f : I → PowerSeries R) (i : Fin d → I) :
    MvPowerSeries (Fin d) R := fun v ↦ ∏ s, (f (i s)).coeff (v s)

theorem independent_splitSeries {I R : Type*} [Fintype I] [CommRing R] {f : I → PowerSeries R}
    (indep : LinearIndependent R (fun i n ↦ (f i).coeff n)) (d : ℕ) :
    LinearIndependent R (@splitSeries I R _ d f) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (independent_products indep d) c
  ext v
  let t := Finsupp.equivFunOnFinite.symm v
  have h := congrArg (MvPowerSeries.coeff t) hc
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  have col (i : Fin d → I) : MvPowerSeries.coeff t (splitSeries f i) = ∏ s, (f (i s)).coeff (v s) := rfl
  simpa only [map_sum, map_smul, map_zero, col] using h

/-- Integer auxiliary function on the d-dimensional formal disc, with
an explicit height bound and strict nonvanishing as a formal series. -/
theorem split_auxiliary {I : Type*} [Fintype I] (f : I → PowerSeries ℤ)
    (indep : LinearIndependent ℤ (fun i n ↦ (f i).coeff n)) (d n : ℕ)
    (more : (d+n).choose n < Fintype.card I ^ d) :
    ∃ c : (Fin d → I) → ℤ, (∑ i, c i • splitSeries f i) ≠ 0 ∧
      ((n+1 : ℕ) : ℕ∞) ≤ (∑ i, c i • splitSeries f i).order ∧
      ‖c‖ ≤ (((Fintype.card I ^ d : ℕ) : ℝ) * max 1 ‖jetMatrix n (@splitSeries I ℤ _ d f)‖) ^
        (((d+n).choose n : ℝ) / ((Fintype.card I ^ d : ℕ) - ((d+n).choose n : ℝ))) := by
  classical
  simpa only [Fintype.card_fin, Fintype.card_fun] using
    integral_auxiliary n _ (independent_splitSeries indep d) (by simpa using more)

end OggCES.CDT
