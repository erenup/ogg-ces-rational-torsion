import GoodFibreWeilBound
import Theorems.Thm_ModularCurve_finite_fixedPoints_frobeniusPlaceModL_iterate_and_card_eq
import Theorems.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors

/-! # Rational places and the order of the good-fibre Jacobian in genus one -/

noncomputable section

namespace ModularCurve.Cuspidal
open AlgebraicCurve
open P2MW.S_ModularCurve_finite_fixedPoints_frobeniusPlaceModL_iterate_and_card_eq.A9819866d
  (gensC adjoin_gensC_eq_top jGenD theta theta_jGenD coe_theta)

private theorem gensC_finite (k : Type*) [Field k] (N : ℕ) [NeZero N] :
    (gensC k N).Finite := by
  classical
  let g : ℕ → LaurentSeries k := fun d =>
    if h : d = 0 then 0 else by have : NeZero d := ⟨h⟩; exact qExpand k d (jqModC k)
  apply Set.Finite.preimage Subtype.val_injective.injOn
  refine ((Finset.range (N + 1)).finite_toSet.image g).subset ?_
  rintro x ⟨d, hne, hdvd, rfl⟩
  refine ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos N) hdvd)), ?_⟩
  simp only [g, dif_neg hne.ne]

private theorem prod_one_sub_of_quadratic (Q : Polynomial ℂ) (monic : Q.Monic)
    (degree : Q.natDegree = 2) :
    (Q.roots.map (fun a => 1 - a)).prod = Q.coeff 0 + 1 - Q.roots.sum := by
  have splits := IsAlgClosed.splits Q
  obtain ⟨a, b, roots⟩ := Multiset.card_eq_two.mp (splits.natDegree_eq_card_roots.symm.trans degree)
  have constant := splits.coeff_zero_eq_prod_roots_of_monic monic
  rw [constant, degree, roots]
  simp
  ring

/-- For a genus-one modular function field, the number of Frobenius-fixed
degree-zero classes equals the number of degree-one places of its prime-field form. -/
theorem goodFibreFixed_card_eq_degree_one_of_genus_one
    (K : Type*) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (halg : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ p ^ n = a) (N : ℕ) [NeZero N]
    (genus : genusFF K (modularFunctionFieldFullC K N) = 1) :
    Nat.card (goodFibreFixed N K p) =
      Nat.card {w : Place (ZMod p) (modularFunctionFieldFullC (ZMod p) N) // w.deg = 1} := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := isCurveOver_modularFunctionFieldFullC (ZMod p) N
  have := isCurveOver_modularFunctionFieldFullC K N
  let ι := ZMod.castHom (dvd_refl p) K
  let : Algebra (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N) :=
    (theta K ι N).toAlgebra
  have emb (x : modularFunctionFieldFullC (ZMod p) N) :
      algebraMap _ (modularFunctionFieldFullC K N) x = theta K ι N x := rfl
  have hfg : ∃ s : Finset (modularFunctionFieldFullC (ZMod p) N),
      IntermediateField.adjoin (ZMod p) (s : Set (modularFunctionFieldFullC (ZMod p) N)) = ⊤ := by
    exact ⟨(gensC_finite (ZMod p) N).toFinset, by
      rw [Set.Finite.coe_toFinset, adjoin_gensC_eq_top]⟩
  have hgen : IntermediateField.adjoin K (Set.range (algebraMap (modularFunctionFieldFullC (ZMod p) N)
      (modularFunctionFieldFullC K N))) = ⊤ := by
    apply top_unique
    rw [← adjoin_gensC_eq_top K N, IntermediateField.adjoin_le_iff]
    rintro y ⟨d, hne, hd, hy⟩
    have := hne
    refine IntermediateField.subset_adjoin K _ ⟨jGenD (ZMod p) N d hd, ?_⟩
    rw [emb, theta_jGenD]
    exact Subtype.ext hy.symm
  have hφ (x : modularFunctionFieldFullC (ZMod p) N) :
      frobeniusModL K N p (algebraMap _ (modularFunctionFieldFullC K N) x) =
        algebraMap _ (modularFunctionFieldFullC K N) (x ^ Nat.card (ZMod p)) := by
    apply Subtype.ext
    rw [Nat.card_zmod, emb, emb, coe_frobeniusModL, coe_theta, coe_theta,
      SubmonoidClass.coe_pow, pow_char_eq_coeffMap_frobenius_qExpand, ZMod.frobenius_zmod,
      coeffMap_id, coeffMap_qExpand]
  have hC := constantsAreBase_of_apply_algebraMap_eq_pow_card (ZMod p) K _ _ hfg hgen
    (frobeniusModL K N p) hφ
  have halg' : ∀ a : K, ∃ n : ℕ, 0 < n ∧ a ^ Nat.card (ZMod p) ^ n = a := by
    simpa only [Nat.card_zmod] using halg
  obtain ⟨hP, hfin, hFI, hN⟩ := frobeniusInputsModL K N (ℓ := p)
  have := hP
  let F := frobeniusModL K N p
  let hI := frobeniusModL_isIntegral K N p
  let T := frobeniusPushforwardModL K N p
  have hT (D : Divisor.degZero (K := K) (F := modularFunctionFieldFullC K N)) :
      T (Pic0.mk D) = Pic0.mk ⟨Divisor.pushforwardAlong F hI D,
        Divisor.pushforwardAlong_mem_degZero F hI D.2⟩ := by
    dsimp only [T]
    rw [frobeniusPushforwardModL_mk hfin hFI hN]
    rfl
  obtain ⟨P, monic, degree, constant, points, classes⟩ :=
    Pic0.exists_monic_natCard_fixedPoints_iterate_eq_resultant_of_pushforwardAlong_frobenius
      (ZMod p) K _ _ hfg hC hgen halg' F hI hφ T hT
  let Q := P.map (Int.castRingHom ℂ)
  have degreeQ : Q.natDegree = 2 := by
    simpa only [Q, monic.natDegree_map, genus, mul_one] using degree
  have constantQ : Q.coeff 0 = (Nat.card (ZMod p) : ℂ) := by
    simp [Q, Polynomial.coeff_map, constant, genus]
  have fibre := (classes 1 one_pos).2.1
  have places := (points 1 one_pos).2
  simp only [Function.iterate_one, pow_one] at fibre places
  have quad := prod_one_sub_of_quadratic Q (monic.map _) degreeQ
  rw [constantQ] at quad
  have eq : Nat.card (Function.fixedPoints (⇑T)) =
      Nat.card (Function.fixedPoints (Place.restrictAlong F hI)) := by
    apply Nat.cast_injective (R := ℂ)
    calc
      (Nat.card (Function.fixedPoints (⇑T)) : ℂ) = _ := fibre
      _ = _ := quad
      _ = (Nat.card (Function.fixedPoints (Place.restrictAlong F hI)) : ℂ) := by
        simpa only [Multiset.map_id'] using places.symm
  have same : (goodFibreFixed N K p : Set _) = Function.fixedPoints (⇑T) := by
    ext z
    change T z - z = 0 ↔ T z = z
    exact sub_eq_zero
  have count := (finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
    (ZMod p) K (modularFunctionFieldFullC (ZMod p) N) (modularFunctionFieldFullC K N)
    hfg hgen F hI hφ 1 one_pos).2
  simp only [Function.iterate_one, Nat.divisors_one, Finset.sum_singleton, one_mul] at count
  refine (Nat.card_congr (Equiv.setCongr same)).trans (eq.trans (count.trans (Nat.card_congr ?_)))
  exact ⟨fun w => ⟨w.val, w.property⟩, fun w => ⟨w.val, w.property⟩, fun _ => rfl, fun _ => rfl⟩

/-- In genus one the explicit prime-field point count is a common multiple
of the orders of the odd-primary rational torsion subgroups. -/
theorem genus_one_prime_field_bound (N p : ℕ) [NeZero N] [Fact p.Prime] (good : ¬ p ∣ N)
    (genus : genusFF (AlgebraicClosure ℚ) (modularFunctionFieldBar N) = 1) :
    let b := Nat.card {w : Place (ZMod p) (modularFunctionFieldFullC (ZMod p) N) // w.deg = 1}
    0 < b ∧ (b : ℝ) ≤ (1 + Real.sqrt p) ^ 2 ∧
      ∀ ℓ : ℕ, ℓ.Prime → 2 < ℓ →
        Finite (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∧
        Nat.card (AddCommGroup.primaryComponent (rationalPoints N) ℓ) ∣ b := by
  obtain ⟨A, σ, hA, hσ⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨p, Fact.out⟩
  let := ValuationSubring.charP_residueField_of_liesOverPrime_def (Fact.out : p.Prime) hA
  let := ValuationSubring.isAlgClosed_residueField_algebraicClosure_rat A
  have hQ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : @Algebra.IsAlgebraic ℤ (AlgebraicClosure ℚ) _ _ (Ring.toIntAlgebra _) :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicClosure ℚ)).mpr hQ
  have periods := fun a => ValuationSubring.exists_pow_prime_pow_eq_self_of_isAlgebraic A p a
  have hN : (N : IsLocalRing.ResidueField A) ≠ 0 := fun e => good ((CharP.cast_eq_zero_iff _ p _).mp e)
  have gs := (genusFF_modularFunctionFieldFullC_eq_genusFF_modularFunctionFieldBar _ N hN).trans genus
  have count := goodFibreFixed_card_eq_degree_one_of_genus_one _ periods N gs
  obtain ⟨finite, each⟩ := primary_card_dvd_goodFibre N p good A hA σ hσ
  have bound := goodFibreFixed_card_le _ periods N
  dsimp only
  rw [← count]
  exact ⟨Nat.card_pos, by simpa only [gs, mul_one] using bound, each⟩

end ModularCurve.Cuspidal
