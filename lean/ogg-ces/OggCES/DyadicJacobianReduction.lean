import OggCES.DyadicGroupReduction
import RationalHeckeAtChar
import Theorems.Thm_GaloisRep_ratLocalizedAt_maximalIdeal_eq_span_natCast

/-!
# Reduction at two on the modular Jacobian

At an odd level, a rational torsion point specializing to zero at two is killed
by two. The reduction map is the one on the FLT modular Jacobian. We descend
the point to the local integers and apply the dyadic filtration to its torsion
subgroup scheme.
-/

noncomputable section
local prefix:max "↧" => CommRingCat.of
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MonObj GrpObj
open scoped MonObj

namespace OggCES.AffineGroupReduction

private theorem integral_square_eq {R k : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Field k] (i : R →+* k)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (nz : (2 : R) ≠ 0)
    (G : Grp (Over (Spec ↧R))) [IsCommMonObj G.X] (n : ℕ) (hn : 0 < n)
    [IsFinite (powerMap G n).hom.hom.left] (x y : Over.mk (𝟙 (Spec ↧R)) ⟶ G.X)
    (hx : x ^ n = 1) (hy : y ^ n = 1)
    (red : Spec.map (CommRingCat.ofHom i) ≫ x.left = Spec.map (CommRingCat.ofHom i) ≫ y.left) :
    x ^ 2 = y ^ 2 := by
  let := i.toAlgebra
  let a := toIntegralBase ((Spec ↧R).asOver (Spec ↧R))
  have ha : a.left = 𝟙 (Spec ↧R) := Spec.map_id _
  have same : baseChangeArrow (D := k) ≫ (a ≫ x) = baseChangeArrow ≫ (a ≫ y) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom i) ≫ a.left ≫ x.left =
      Spec.map (CommRingCat.ofHom i) ≫ a.left ≫ y.left
    exact (congrArg (fun u : Spec ↧R ⟶ Spec ↧R ↦ Spec.map (CommRingCat.ofHom i) ≫ u ≫ x.left) ha).trans
      ((by simpa only [Category.id_comp] using red : Spec.map (CommRingCat.ofHom i) ≫ 𝟙 _ ≫ x.left =
          Spec.map (CommRingCat.ofHom i) ≫ 𝟙 _ ≫ y.left).trans
        (congrArg (fun u : Spec ↧R ⟶ Spec ↧R ↦ Spec.map (CommRingCat.ofHom i) ≫ u ≫ y.left) ha).symm)
  have eqn := dyadic_kernel_of_affine_power (D := k) G hm nz n hn ((a ≫ x) / (a ≫ y))
    (by rw [div_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hx, hy, div_self'])
    (by rw [GrpObj.comp_div, same, div_self'])
  rw [div_pow, div_eq_one, ← MonObj.comp_pow, ← MonObj.comp_pow] at eqn
  apply Over.OverMorphism.ext
  have h := congrArg Over.Hom.left eqn
  change a.left ≫ (x ^ 2).left = a.left ≫ (y ^ 2).left at h
  have ex : a.left ≫ (x ^ 2).left = (x ^ 2).left :=
    (congrArg (fun u : Spec ↧R ⟶ Spec ↧R ↦ u ≫ (x ^ 2).left) ha).trans (Category.id_comp _)
  have ey : a.left ≫ (y ^ 2).left = (y ^ 2).left :=
    (congrArg (fun u : Spec ↧R ⟶ Spec ↧R ↦ u ≫ (y ^ 2).left) ha).trans (Category.id_comp _)
  exact ex.symm.trans (h.trans ey)

/-- Rational torsion sections with the same dyadic reduction have equal doubles. -/
theorem relative_double_eq {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [IsNoetherianRing R] [Algebra R ℚ] [IsFractionRing R ℚ] {X : Scheme.{0}}
    {f : X ⟶ Spec ↧R} [IsProper f] {K : Type} [Field K] [Algebra ℚ K] [IsGalois ℚ K]
    {k : Type} [Field k] (i : R →+* k) (t : Spec ↧K ⟶ Spec ↧R)
    (gen : t = geometricGeneric (K := K) (R := R))
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(2 : R)}) (nz : (2 : R) ≠ 0)
    (L : RelativeGroupLaw R f) (hc : L.IsCommutative) (n : ℕ) (hn : 0 < n)
    (finite : IsFinite (L.schemeNsmul n)) {J : Type} [AddGroup J]
    (e : J ≃ SchemeHomOver t f) (add : ∀ x y, e (x + y) = L.mul t (e x) (e y)) (z w : J)
    (fixed : ∀ x ∈ ({z,w} : Set J), ∀ σ : K ≃ₐ[ℚ] K,
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (e x).1 = (e x).1)
    (hz : n • z = 0) (hw : n • w = 0)
    (red : ∀ x y : Spec ↧R ⟶ X, x ≫ f = 𝟙 _ → y ≫ f = 𝟙 _ →
      t ≫ x = (e z).1 → t ≫ y = (e w).1 →
      Spec.map (CommRingCat.ofHom i) ≫ x = Spec.map (CommRingCat.ofHom i) ≫ y) :
    2 • z = 2 • w := by
  subst t
  let G := ofRelative L
  let : IsProper G.X.hom := ‹IsProper f›
  let : IsCommMonObj G.X := ofRelative_comm L hc
  let : IsFinite (powerMap G n).hom.hom.left := relative_powerMap L hc n ▸ finite
  let t := geometricGeneric (K := K) (R := R)
  let φ := relativePointsHom t L e add
  have lift (v : J) (hv : v ∈ ({z,w} : Set J)) (kill : n • v = 0) :=
    integral_primary_of_fixed G (φ (Multiplicative.ofAdd v)) (fixed v hv) n
      (by rw [← map_pow, ← ofAdd_nsmul, kill, ofAdd_zero, map_one])
  obtain ⟨x, hx, kx⟩ := lift z (by simp) hz
  obtain ⟨y, hy, ky⟩ := lift w (by simp) hw
  have same := integral_square_eq i hm nz G n hn x y kx ky
    (red x.left y.left x.w y.w (congrArg Over.Hom.left hx) (congrArg Over.Hom.left hy))
  apply Multiplicative.ofAdd.injective
  apply relativePointsHom_injective t L e add
  change φ (Multiplicative.ofAdd (2 • z)) = φ (Multiplicative.ofAdd (2 • w))
  rw [ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, ← hx, ← hy, ← MonObj.comp_pow,
    ← MonObj.comp_pow, same]

end OggCES.AffineGroupReduction

namespace ModularCurve
open IsLocalRing OggCES.AffineGroupReduction JZeroNeronObjectAtP

/-- At every odd level, the kernel on Galois-fixed torsion of the actual
Jacobian reduction at two has exponent dividing two. -/
theorem jZero_two_nsmul_eq_zero_of_reduction_eq_zero (N : ℕ) [NeZero N]
    (hN : ¬ 2 ∣ N) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 2)
    [CharP (ResidueField A) 2] (z : JZero N)
    (fixed : ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ • z = z)
    (torsion : IsOfFinAddOrder z) (red : reductionModL A N z = 0) : 2 • z = 0 := by
  let := GaloisRep.isLocalization_ratLocalizedAt (p := 2) Nat.prime_two
  let := GaloisRep.isDiscreteValuationRing_ratLocalizedAt 2 Nat.prime_two
  let := GaloisRep.isFractionRing_ratLocalizedAt 2
  obtain ⟨n, hn, kill⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp torsion
  obtain ⟨M, hJ, _, pr, _⟩ := JZeroNeronObjectAtP.exists_levelModel_isJacobian N 2 hN A hA
  let L := M.law
  have hc : L.IsCommutative := hJ.2.1
  obtain ⟨g, hg⟩ := L.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing
  have fin := (L.isFinite_flat_schemeKerStr_and_schemeNsmul_of_abelianSchemePropertyBundle
    hc hJ.1 g n hn.ne').2.2.2.2.1
  have gen : genPt 2 = geometricGeneric (K := AlgebraicClosure ℚ) (R := baseRing 2) := by
    rw [geometricGeneric, genPt, ← Spec.map_comp]
    rfl
  have hm : maximalIdeal (baseRing 2) = Ideal.span {(2 : baseRing 2)} := by
    exact GaloisRep.ratLocalizedAt.maximalIdeal_eq_span_natCast 2 Nat.prime_two
  suffices h : (2 : ℕ) • z = 2 • (0 : JZero N) by simpa using h
  refine OggCES.AffineGroupReduction.relative_double_eq M.toκ (genPt 2) gen hm (by norm_num)
    L hc n hn fin M.pts hJ.2.2.1 z 0 ?_ kill (nsmul_zero _) ?_
  · intro v hv σ
    have hv' : σ • v = v := by
      rcases Set.mem_insert_iff.mp hv with rfl | h
      · exact fixed σ
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact (DistribSMul.toAddMonoidHom (JZero N) σ).map_zero
    exact (hJ.2.2.2.1 σ v).symm.trans (congrArg (fun x ↦ (M.pts x).1) hv')
  · intro x y hxf hyf hx hy
    have comp (v : Spec ↧(baseRing 2) ⟶ M.D₀.P) (hv : v ≫ M.D₀.toBase = 𝟙 _)
        (q : JZero N) (hq : genPt 2 ≫ v = (M.pts q).1) :
        Spec.map (CommRingCat.ofHom M.toκ) ≫ v = (M.toLevelData.ptsSp (reductionModL A N q)).1 := by
      let b : SchemeHomOver (Spec.map (CommRingCat.ofHom M.ρ)) M.D₀.toBase :=
        ⟨M.σA ≫ v, by rw [Category.assoc, hv, Category.comp_id]⟩
      have gg : barPt A ≫ b.1 = (M.pts q).1 := by
        change barPt A ≫ M.σA ≫ v = _
        rw [← Category.assoc, M.barPt_σA, hq]
      have rr := LevelModel.ptsSp_symm_schemeHomOverComp_resPt_eq_reductionModL N 2 hN A hA M hJ q b gg
      have e := congrArg (fun q ↦ (M.toLevelData.ptsSp q).1) rr
      rw [Equiv.apply_symm_apply] at e
      have baseEq : Spec.map (CommRingCat.ofHom M.toκ) ≫ v = resPt A ≫ M.σA ≫ v := by
        rw [← Category.assoc, ← Spec.map_comp]
        rfl
      exact baseEq.trans e
    exact (comp x hxf z hx).trans ((congrArg (fun q ↦ (M.toLevelData.ptsSp q).1)
      (red.trans (map_zero (reductionModL A N)).symm)).trans (comp y hyf 0 hy).symm)

end ModularCurve
