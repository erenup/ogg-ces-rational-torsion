import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Certifying finite abelian cokernels by integer matrix identities -/

noncomputable section
namespace OggCES.IntegerCokernel

open Matrix

/-- Interpret a rectangular table of integer entries as a finite matrix. -/
def ofRows {m n : ℕ} (entries : Array (Array ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j ↦ (entries.getD i.val #[]).getD j.val 0

/-- Entrywise comparison on finite integer matrices, also used for closed certificate data. -/
def tableEq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange n).all fun j ↦ decide (A i j = B i j)

theorem eq_of_tableEq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : tableEq A B = true) : A=B := by
  funext i j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The componentwise map from integer coordinates to the proposed cyclic factors. -/
def residues (d : J → ℕ) : (J → ℤ) →+ (∀ j, ZMod (d j)) where
  toFun x j := (x j : ZMod (d j))
  map_zero' := by ext; exact Int.cast_zero
  map_add' x y := by ext j; exact Int.cast_add _ _

private theorem residues_diagonal (d : J → ℕ) (v : J → ℤ) :
    residues d (diagonal (fun j ↦ (d j : ℤ)) *ᵥ v) = 0 := by
  funext j
  change (((diagonal (fun i ↦ (d i:ℤ)) *ᵥ v) j : ℤ):ZMod (d j)) = 0
  rw [mulVec_diagonal,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

/-- The four identities certify the cokernel of the ambient integer matrix.
C gives residue coordinates, L lifts them, and Q and B give integral
preimages of the resulting relations. -/
def equivOfRelations (M : Matrix I I ℤ) (d : J → ℕ)
    (C : Matrix J I ℤ) (L : Matrix I J ℤ) (Q : Matrix I I ℤ)
    (B : Matrix I J ℤ) (W : Matrix J I ℤ) (Z : Matrix J J ℤ)
    (ann : C*M = diagonal (fun j ↦ (d j:ℤ))*W)
    (lift : C*L = 1 + diagonal (fun j ↦ (d j:ℤ))*Z)
    (identity : M*Q = 1-L*C) (multiple : M*B = L*diagonal (fun j ↦ (d j:ℤ))) :
    ((I → ℤ) ⧸ M.mulVecLin.toAddMonoidHom.range) ≃+ (∀ j, ZMod (d j)) := by
  let f := (residues d).comp C.mulVecLin.toAddMonoidHom
  let D := diagonal (fun j ↦ (d j:ℤ))
  have onto : Function.Surjective f := by
    intro a
    choose x hx using fun j ↦ ZMod.intCast_surjective (a j)
    refine ⟨L *ᵥ x,?_⟩
    change residues d (C *ᵥ (L *ᵥ x)) = a
    rw [mulVec_mulVec,lift,add_mulVec,one_mulVec,← mulVec_mulVec,map_add,residues_diagonal,add_zero]
    exact funext hx
  have ker : M.mulVecLin.toAddMonoidHom.range = f.ker := by
    apply le_antisymm
    · rintro y ⟨v,rfl⟩
      change residues d (C *ᵥ (M *ᵥ v)) = 0
      rw [mulVec_mulVec,ann,← mulVec_mulVec,residues_diagonal]
    · intro x zero
      have div (j : J) : (d j:ℤ) ∣ (C *ᵥ x) j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (show f x = 0 from zero) j)
      choose t ht using div
      have eqn : D *ᵥ t = C *ᵥ x := by
        funext j
        exact (mulVec_diagonal _ _ _).trans (ht j).symm
      refine ⟨Q *ᵥ x + B *ᵥ t,?_⟩
      change M *ᵥ (Q *ᵥ x + B *ᵥ t) = x
      rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,identity,multiple,sub_mulVec,one_mulVec,
        ← mulVec_mulVec,← mulVec_mulVec,show diagonal (fun j ↦ (d j:ℤ)) *ᵥ t = _ from eqn,sub_add_cancel]
  exact (QuotientAddGroup.quotientAddEquivOfEq ker).trans (QuotientAddGroup.quotientKerEquivOfSurjective f onto)

end OggCES.IntegerCokernel

