import OggCES.OrdinaryCompositeRootBounds
import OggCES.OrdinaryTowerRoot

/-! # Integer CDT for ordinary radicals of any positive degree -/

noncomputable section
namespace OggCES.J0.PadicDisc.Composite
open Filter Function PowerSeries UpperHalfPlane ModularForm TraceCongruence CongruenceFourier CongruenceSubgroup
open scoped Topology Manifold MatrixGroups NumberField Polynomial

/-- A rational modular function with n-divisible open divisor has an exact n-th
root in the full tower if its normalized local unit has an n-th root at every
prime dividing n. -/
theorem tower_root_of_local_units (cdt : IntegerCDT) {N n : ℕ} (hn : 0 < N) (pos : 0 < n)
    (x : IntegralFourier.jField N) (nx : x.val ≠ 0) (divisor : FourierDivisor.OrdersDivisible hn.ne' x n)
    (wild : ∀ (p : ℕ) [Fact p.Prime], p ∣ n → ∃ U : Weierstrass.Series p, constantCoeff U = 1 ∧
      U^n = (Weierstrass.unitPart (fourierUnit p x nx)).val) :
    ∃ y : tower, y^n = (rationalFixedEmbedding N x).val := by
  let crit := IntegralClearingCriterion.ofIntegerCDT cdt
  obtain ⟨G, hG⟩ := exists_rational_expansion x.val nx
  obtain ⟨F, mer, atPoint, rRoot, tRoot, A, B, b, c, U, nc, hu, u₀, series, repr, cusp⟩ :=
    roots_and_rational_cusp hn x nx G hG n 1 pos divisor
  have plain : (fun z : ℍ ↦ F z) = evaluateOnGammaZero hn A / evaluateOnGammaZero hn B := funext repr
  obtain ⟨modR, _⟩ := ComplexFourier.plane_radicands_modular hn one_pos A B
  obtain ⟨z, rp, _⟩ := regular_points hn one_pos repr nc hu u₀ cusp
  obtain ⟨R⟩ := root_with_width pos rRoot (plain ▸ modR) ⟨z, rp⟩
  obtain ⟨S, t, d, V, s₀, sp, d0, da, hv, v₀, rv, tV⟩ :=
    plain_cusp_series_of_pos pos hn G hG.1 R nc hu u₀ series repr cusp
  obtain ⟨Z,nZ,hZ⟩ := tRoot
  let w := R.width
  have hw := R.width_pos
  have nn : FourierDivisor.function hn.ne' x ≠ 0 := fun e ↦ nx ((JFourier.asLaurent ℚ).injective
    ((congrArg Subtype.val e).trans (map_zero _).symm))
  obtain ⟨P₀,p₀,clear⟩ := ComplexFourier.holomorphic_root_clearings hn _ nn F mer atPoint pos
    R.root Z R.normal.meromorphicOn nZ.meromorphicOn R.power (fun v ↦ hZ v v.im_pos)
  have sp' : (S : PowerSeries ℚ)^n = map (Rat.castHom ℚ) G := by simpa using sp
  obtain ⟨P,pn,pd,M,hM,W,hW⟩ := bounded_branch (K := ℚ) pos hn.ne' x nx divisor P₀ p₀ G hG (S : PowerSeries ℚ) s₀ sp' (fun p _ ↦ all_unit_roots (p:=p) pos x nx wild)
  let I := PoleClearing.integralClearingForm P
  let D := expand w hw.ne' (map (Int.castRingHom ℂ) I)
  have normalized : ScaledIntegral (D * taylorAtZero V) := by
    have integrals : map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) I) = map (Int.castRingHom ℂ) I := by
      ext i; simp
    have bdd := scaled_of_rational_bound hM hw.ne' W hW
    rw [tV,map_expand]
    simpa only [map_mul,integrals,D,I] using bdd
  obtain ⟨H,hh,hprod⟩ := (clear P pn pd).1
  let form := RationalTranslation.fullFormAt (PoleClearing.clearingForm P) 1
  have modular := crit.congruence_of_cleared_root R one_pos form
    (SlashInvariantFormClass.periodic_comp_ofComplex (PoleClearing.clearingForm P) (by simp))
    (RootCongruence.clearingForm_nonzero pn) (clearing_taylor_at_width P hw) hv rv (normalized.mul_scalar d0)
    (F := fun z : ℍ ↦ H z) (fun z ↦ (hh z z.im_pos).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z))
    (fun z ↦ by
      filter_upwards [hprod z,mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)] with u e hu
      change H (ofComplex u) = ((PoleClearing.clearingForm P ∘ ofComplex)*R.root) u
      simpa only [ofComplex_apply_of_im_pos hu] using e) (by trivial)
  have coeffs (i : ℕ) : IsAlgebraic ℚ (d*(taylorAtZero V).coeff i) := by
    rw [tV,coeff_map]
    exact isAlgebraic_iff_isIntegral.mpr (da.isIntegral.mul (isIntegral_algebraMap (x := (expand w hw.ne' S.val).coeff i)))
  let L := laurent t d (taylorAtZero V)
  have rep : Represents w (fun z : ℍ ↦ R.root z) L := ⟨R.germ,V,t,d,R.at_infinity,hv,v₀,rv,coeffs,rfl⟩
  let i : TowerGenerator := ⟨⟨R.width, R.width_pos⟩, _, modular, L, rep⟩
  exact ⟨i.value, R.exact_power hn x z (mer _ z.im_pos) (atPoint z) modular L rep⟩

end OggCES.J0.PadicDisc.Composite

