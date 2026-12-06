import OggCES.OpenPlaceSeparation

/-! Two branches of a normalized curve with the same residue point agree
after identifying a local uniformizer in a common discrete germ field. -/

section
noncomputable section
namespace OggCES.J0.NormalizedBranch
open WithZero IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem le_step {v : ℤᵐ⁰} (h : v < 1) : v ≤ exp (-1 : ℤ) := by
  apply (lt_mul_exp_iff_le exp_ne_zero).mp
  simpa only [← exp_add,neg_add_cancel,exp_zero] using h

theorem rigid {k R K E : Type*} [Field k] [CommRing R] [IsDedekindDomain R]
    [Algebra k R] [Field K] [Algebra R K] [IsFractionRing R K] [Field E]
    (p : HeightOneSpectrum R) (s : R →ₐ[k] k) (ker : p.asIdeal = RingHom.ker s.toRingHom)
    (f g : K →+* E) (v : Valuation E ℤᵐ⁰) (π : K) (gen : p.valuation K π = exp (-1:ℤ))
    (fixed : f π = g π) (tiny : v (f π) < 1)
    (bounded : ∀ x : K, p.valuation K x ≤ 1 → v (f x) ≤ 1 ∧ v (g x) ≤ 1)
    (constants : ∀ c : k, f (algebraMap R K (algebraMap k R c)) = g (algebraMap R K (algebraMap k R c))) :
    f = g := by
  classical
  let w := p.valuation K
  let lift := fun c : k ↦ algebraMap R K (algebraMap k R c)
  have mem (a : R) : a ∈ p.asIdeal ↔ s a = 0 := by rw [ker]; rfl
  have split (x : K) (hx : w x ≤ 1) : ∃ (c : k) (y : K), w y ≤ 1 ∧ x=lift c+π*y := by
    obtain ⟨a,d,xd⟩ := p.exists_primeCompl_mul_eq_of_integer x hx
    let c := s a / s d.val
    have nd : s d.val ≠ 0 := fun h ↦ d.property ((mem _).mpr h)
    have small : a - algebraMap k R c*d.val ∈ p.asIdeal := by
      apply (mem _).mpr
      rw [map_sub,map_mul,s.commutes,Algebra.algebraMap_self_apply,div_mul_cancel₀ _ nd,sub_self]
    have valSmall : w (algebraMap R K (a-algebraMap k R c*d.val)) < 1 := by
      exact (p.valuation_lt_one_iff_mem _).mpr small
    have unit : w (algebraMap R K d.val) = 1 := by
      exact p.valuation_eq_one_iff_notMem.mpr d.property
    have eqn : (x-lift c)*algebraMap R K d.val = algebraMap R K (a-algebraMap k R c*d.val) := by
      rw [sub_mul,xd,map_sub,map_mul]
    have sx : w (x-lift c) ≤ exp (-1:ℤ) := by
      apply le_step
      rw [← eqn,map_mul,unit,mul_one] at valSmall
      exact valSmall
    have nπ : π ≠ 0 := fun h ↦ exp_ne_zero (gen.symm.trans (h ▸ map_zero _))
    refine ⟨c,(x-lift c)/π,?_,?_⟩
    · rw [map_div₀,show w π = exp (-1:ℤ) from gen]
      exact (div_le_one₀ (exp_pos)).mpr sx
    · field_simp
      ring
  have agree (n : ℕ) (x : K) (hx : w x ≤ 1) : v (f x-g x) ≤ exp (-(n:ℤ)) := by
    induction n generalizing x with
    | zero => simpa using v.map_sub_le (bounded x hx).1 (bounded x hx).2
    | succ n ih =>
      obtain ⟨c,y,hy,rfl⟩ := split x hx
      have id : f (lift c+π*y) - g (lift c+π*y) = f π * (f y - g y) := by
        rw [map_add,map_add,map_mul,map_mul,← constants,← fixed,mul_sub]
        abel
      rw [id,map_mul]
      calc
        _ ≤ exp (-1:ℤ) * exp (-(n:ℤ)) := mul_le_mul' (le_step tiny) (ih y hy)
        _ = _ := by rw [← exp_add]; congr 1; omega
  apply IsFractionRing.ringHom_ext (A:=R)
  intro a
  by_contra ne
  have nz := (map_ne_zero v).mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_exp_neg_natCast_lt nz
  exact hn.not_ge (agree n _ (p.valuation_le_one a))

end OggCES.J0.NormalizedBranch
