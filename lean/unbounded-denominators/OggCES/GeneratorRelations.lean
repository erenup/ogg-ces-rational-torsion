module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace OggCES.J0.CongruenceFourier

/-- An assignment on field generators extends uniquely if it preserves and reflects
all finite polynomial relations over the integers. -/
theorem extend_generators {I K L : Type*} [Field K] [Field L]
    (a : I → K) (b : I → L) (gen : Subfield.closure (Set.range a) = ⊤)
    (compatible : ∀ (n : ℕ) (s : Fin n → I) (P : MvPolynomial (Fin n) ℤ),
      MvPolynomial.eval₂ (Int.castRingHom K) (a ∘ s) P = 0 ↔
      MvPolynomial.eval₂ (Int.castRingHom L) (b ∘ s) P = 0) :
    ∃! f : K →+* L, ∀ i, f (a i) = b i := by
  classical
  let A := MvPolynomial.eval₂Hom (Int.castRingHom K) a
  let B := MvPolynomial.eval₂Hom (Int.castRingHom L) b
  have rel (P : MvPolynomial I ℤ) : A P = 0 ↔ B P = 0 := by
    obtain ⟨n, s, _, P, rfl⟩ := MvPolynomial.exists_fin_rename P
    simpa only [A, B, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
      using compatible n s P
  have agree (P Q : MvPolynomial I ℤ) : A P = A Q ↔ B P = B Q := by
    simpa only [map_sub, sub_eq_zero] using rel (P - Q)
  let pre (x : A.range) := x.property.choose
  have pre_spec (x : A.range) : A (pre x) = x.val := x.property.choose_spec
  let base : A.range →+* L := {
    toFun x := B (pre x)
    map_one' := ((agree _ 1).mp (by rw [pre_spec, map_one]; rfl)).trans (map_one B)
    map_zero' := ((agree _ 0).mp (by rw [pre_spec, map_zero]; rfl)).trans (map_zero B)
    map_add' x y := ((agree _ (pre x + pre y)).mp (by
      rw [pre_spec, map_add, pre_spec, pre_spec]; rfl)).trans (map_add B _ _)
    map_mul' x y := ((agree _ (pre x * pre y)).mp (by
      rw [pre_spec, map_mul, pre_spec, pre_spec]; rfl)).trans (map_mul B _ _) }
  have inj : Function.Injective base := by
    intro x y h
    apply Subtype.ext
    simpa only [pre_spec] using (agree (pre x) (pre y)).mpr h
  have contained : Subring.closure (Set.range a) ≤ A.range := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, by simp [A]⟩
  let : IsFractionRing A.range K := IsFractionRing.of_field A.range K (fun x ↦ by
    have hx : x ∈ Subfield.closure (Set.range a) := gen ▸ Subfield.mem_top x
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.mp hx
    exact ⟨⟨y, contained hy⟩, ⟨z, contained hz⟩, e.symm⟩)
  let hom : K →+* L := IsFractionRing.lift inj
  have on_vars (i : I) : hom (a i) = b i := by
    let x : A.range := ⟨A (MvPolynomial.X i), ⟨_, rfl⟩⟩
    have hx : algebraMap A.range K x = a i := by
      change A (MvPolynomial.X i) = a i
      simp [A]
    rw [← hx]
    change IsFractionRing.lift inj (algebraMap A.range K x) = b i
    rw [IsFractionRing.lift_algebraMap]
    change B (pre x) = b i
    exact ((agree _ (MvPolynomial.X i)).mp (pre_spec x)).trans (by simp [B])
  refine ⟨hom, on_vars, fun g hg ↦ RingHom.eq_of_eqOn_of_field_closure_eq_top gen ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hg i).trans (on_vars i).symm

end OggCES.J0.CongruenceFourier
