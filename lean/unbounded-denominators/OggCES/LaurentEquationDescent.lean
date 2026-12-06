module

public import OggCES.JFiniteExtension

/-! Descent of a monic equation in two Laurent series along any ground-field
embedding, with the leading term and the degree preserved. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.LaurentEquation

open Polynomial HahnSeries LaurentDescent

variable {K L : Type*} [Field K] [Field L]

def change (ι : K →+* L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := x.map ι
  map_one' := HahnSeries.map_one ι.toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero ι.toZeroHom
  map_add' _ _ := HahnSeries.map_add ι.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul ι.toNonUnitalRingHom

@[simp] theorem change_coeff (ι : K →+* L) (x : LaurentSeries K) (i : ℤ) :
    (change ι x).coeff i = ι (x.coeff i) := rfl

@[simp] theorem change_C (ι : K →+* L) (c : K) :
    change ι (HahnSeries.C c) = HahnSeries.C (ι c) := by
  ext i
  by_cases h : i = 0 <;> simp [HahnSeries.C_apply,h]

theorem change_eval (ι : K →+* L) (x y : LaurentSeries K) (P : K[X][X]) :
    change ι (eval₂vars x y P) =
      eval₂vars (change ι x) (change ι y) (P.map (mapRingHom ι)) := by
  change change ι (P.eval₂ _ _) = (P.map _).eval₂ _ _
  rw [hom_eval₂,eval₂_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro a
    simpa using change_C ι a
  · simp

def retract [Algebra K L] (D : L →ₗ[K] K) : LaurentSeries L →+ LaurentSeries K where
  toFun x := x.map D
  map_zero' := HahnSeries.map_zero D.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add D.toAddMonoidHom

theorem retract_mul [Algebra K L] (D : L →ₗ[K] K) (x : LaurentSeries L) (y : LaurentSeries K) :
    retract D (x * change (algebraMap K L) y) = retract D x * y := by
  classical
  ext n
  have sub : (retract D x).support ⊆ x.support := x.support_map_subset D.toAddMonoidHom.toZeroHom
  change D ((x*change (algebraMap K L) y).coeff n) = _
  rw [HahnSeries.coeff_mul,HahnSeries.coeff_mul_left' x.isPWO_support sub,map_sum]
  apply Finset.sum_congr
  · ext p
    simp [Finset.mem_antidiagonal,HahnSeries.mem_support]
  · intro p _
    change D (x.coeff p.1 * algebraMap K L (y.coeff p.2)) = D (x.coeff p.1) * y.coeff p.2
    rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem retract_C [Algebra K L] (D : L →ₗ[K] K) (a : L) :
    retract D (HahnSeries.C a) = HahnSeries.C (D a) := by
  ext i
  change D ((HahnSeries.single (0 : ℤ) a).coeff i) = (HahnSeries.single (0 : ℤ) (D a)).coeff i
  by_cases h : i = 0 <;> simp [h]

theorem retract_eval [Algebra K L] (D : L →ₗ[K] K) (x : LaurentSeries K) (A : L[X]) :
    ∃ a : K[X], retract D (A.eval₂ HahnSeries.C (change (algebraMap K L) x)) = a.eval₂ HahnSeries.C x := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p',ep⟩ := hp
    obtain ⟨q',eqn⟩ := hq
    exact ⟨p'+q',by rw [eval₂_add,map_add,ep,eqn,eval₂_add]⟩
  | monomial n c =>
    exact ⟨monomial n (D c),by rw [eval₂_monomial,eval₂_monomial,← map_pow,retract_mul,retract_C]⟩

/-- The formal monic relation descends to the field containing the two input
series, even when its coefficients originally lie in a transcendental extension. -/
theorem descend (ι : K →+* L) (x y : LaurentSeries K) (P : L[X][X]) (monic : P.Monic)
    (vanishes : eval₂vars (change ι x) (change ι y) P = 0) :
    ∃ Q : K[X][X], Q.Monic ∧ Q.natDegree = P.natDegree ∧ eval₂vars x y Q = 0 := by
  classical
  let _ : Algebra K L := ι.toAlgebra
  obtain ⟨D,fix⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1:L) ≠ 0)
  let m := P.natDegree
  choose p ep using fun i : ℕ ↦ retract_eval D x (P.coeff i)
  let c (i : ℕ) : K[X] := if i = m then 1 else p i
  have hcoeff (i : ℕ) : retract D ((P.coeff i).eval₂ HahnSeries.C (change (algebraMap K L) x)) =
      (c i).eval₂ HahnSeries.C x := by
    by_cases hi : i = m
    · subst i
      have top : P.coeff m = 1 := monic
      simpa [top,c,fix] using retract_C D 1
    · simpa [c,hi] using ep i
  let Q := ofFn (m+1) (fun i ↦ c i)
  have hi : Q.natDegree ≤ m := Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos m) _)
  have tc : Q.coeff m = 1 := by simp [Q,c]
  refine ⟨Q,monic_of_natDegree_le_of_coeff_eq_one m hi tc,natDegree_eq_of_le_of_coeff_ne_zero hi (tc ▸ one_ne_zero),?_⟩
  have h := congrArg (retract D) vanishes
  change retract D (P.eval₂ (eval₂RingHom HahnSeries.C (change (algebraMap K L) x))
    (change (algebraMap K L) y)) = retract D 0 at h
  rw [eval₂_eq_sum_range,map_sum,map_zero] at h
  simp only [coe_eval₂RingHom,← map_pow,retract_mul,hcoeff] at h
  change Q.eval₂ (eval₂RingHom HahnSeries.C x) y = 0
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hi)]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i mem
  rw [show Q.coeff i = c i from ofFn_coeff_eq_val_of_lt _ (Finset.mem_range.mp mem)]
  rfl

end OggCES.J0.LaurentEquation
