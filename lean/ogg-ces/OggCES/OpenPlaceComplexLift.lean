import OggCES.OpenPlaceOrbitNorm
import OggCES.OpenPlaceInteriorCenter
import OggCES.TowerInteriorValuations

/-! Every finite closed point of the rational normalized curve has a complex
analytic lift. The germ order there is the normalized order times 1, 2 or 3. -/

section
noncomputable section
namespace OggCES.J0.CongruenceFourier.OpenPlace
open IsDedekindDomain Polynomial GlobalTate UpperHalfPlane WithZero
open scoped Polynomial MatrixGroups
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable orbitAlg

variable {N : ℕ} (hn : 0 < N)
local notation "A" => affineRing ℚ N hn.ne'
local notation "K" => field ℚ N hn.ne'

private theorem valuation_field (z : ℍ) (x : K) :
    towerValuation z (orbitIntoTower (fieldInto hn x)) = ComplexFourier.interiorValuation hn z x := by
  obtain ⟨v,rfl⟩ := (Degeneracy.fourierEquiv hn.ne').surjective x
  rw [fieldInto_fourier]
  exact towerValuation_rational hn v z

private theorem product_in_ideal (v : HeightOneSpectrum A) (b : A) (nb : b ≠ 0) (hb : b ∈ v.asIdeal)
    (D : ℚ[X]) (eqn : poly D = product (fieldInto hn b.val)) : algebraMap ℚ[X] A D ∈ v.asIdeal := by
  let d := polynomialBase ℚ N hn.ne' D
  have n : (b.val : K) ≠ 0 := fun h ↦ nb (Subtype.ext h)
  have nz : fieldInto hn b.val ≠ 0 := (map_ne_zero_iff _ (fieldInto hn).injective).2 n
  have integr := b.property.map (fieldHom hn)
  have quot := product_quotient_integral nz integr
  have hr : IsIntegral ℚ[X] (d / b.val) := by
    apply (isIntegral_algHom_iff (fieldHom hn) (fieldHom hn).injective).1
    change IsIntegral ℚ[X] (fieldInto hn (d / b.val))
    rw [map_div₀,show fieldInto hn d = product (fieldInto hn b.val) from (fieldInto_poly hn D).trans eqn]
    exact quot
  let t : A := ⟨_,hr⟩
  have eqr : algebraMap ℚ[X] A D = t*b := Subtype.ext (by
    change d = d/b.val * b.val
    rw [div_mul_cancel₀ _ n])
  rw [eqr]
  exact v.asIdeal.mul_mem_left t hb

private theorem product_zero_lift (b : A) (P D : ℚ[X]) (ir : Irreducible P)
    (z : ℍ) (root : aeval (analyticJ z) P = 0)
    (dv : P ∣ D) (eqn : poly D = product (fieldInto hn b.val)) :
    ∃ g : SL(2,ℤ), ComplexFourier.interiorValuation hn (g • z) (b.val : K) < 1 := by
  classical
  obtain ⟨Q,rfl⟩ := dv
  let w := towerValuation z
  have wp (F : ℚ[X]) : w (orbitIntoTower (poly F)) = ComplexFourier.interiorValuation hn z (polynomialBase ℚ N hn.ne' F) := by
    rw [← fieldInto_poly hn F]
    exact valuation_field hn z _
  have s : w (orbitIntoTower (poly P)) < 1 := by
    obtain ⟨k,hk,_,ord⟩ := ComplexFourier.polynomial_order_j hn P ir.ne_zero ir.separable z root
    rw [wp,ord,← exp_zero]
    exact exp_lt_exp.mpr (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hk))
  have bq : w (orbitIntoTower (poly Q)) ≤ 1 := by
    rw [wp]
    exact ComplexFourier.interior_bounded hn z (algebraMap ℚ[X] A Q)
  have lt : w (orbitIntoTower (product (fieldInto hn b.val))) < 1 := by
    rw [← eqn,map_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le bq).trans_lt s
  obtain ⟨y,hy,small⟩ : ∃ y ∈ conjugates (fieldInto hn b.val), w (orbitIntoTower y) < 1 := by
    by_contra! no
    rw [product,map_prod,map_prod] at lt
    exact lt.not_ge (Finset.one_le_prod no)
  obtain ⟨σ,g,rfl⟩ := mem_conjugates.mp hy
  have gal : orbitGalois σ (fieldInto hn b.val) = fieldInto hn b.val := by
    obtain ⟨v,hv⟩ := (Degeneracy.fourierEquiv hn.ne').surjective (b.val : K)
    rw [← hv,fieldInto_fourier,rat_galois]
  rw [gal,orbitRightSlash_inclusion] at small
  change towerValuation z (modularSlash g (orbitIntoTower (fieldInto hn b.val))) < 1 at small
  rw [towerValuation_slash,valuation_field] at small
  exact ⟨g,small⟩

theorem closed_point_lift (v : HeightOneSpectrum A) :
    ∃ (z : ℍ) (m : ℤ), 0 < m ∧ m ≤ 3 ∧ ∀ x : K,
      -log (ComplexFourier.interiorValuation hn z x) = m * -log (v.valuation K x) := by
  obtain ⟨P,z,ir,root,under⟩ := below_polynomial hn v
  let t := algebraMap ℚ[X] A P
  have n : t ≠ 0 := by
    obtain ⟨k,_,_,ord⟩ := ComplexFourier.polynomial_order_j hn P ir.ne_zero ir.separable z root
    intro eqn
    have e := congrArg (algebraMap A K) eqn
    change polynomialBase ℚ N hn.ne' P = 0 at e
    rw [e,map_zero] at ord
    exact exp_ne_zero ord.symm
  obtain ⟨b,nb,hb,only⟩ := OpenPlaceSeparation.separator v n ((under P).2 dvd_rfl)
  obtain ⟨D,eqn⟩ := product_polynomial (b.property.map (fieldHom hn))
  obtain ⟨g,sg⟩ := product_zero_lift hn b P D ir z root ((under D).1 (product_in_ideal hn v b nb hb D eqn)) eqn
  exact ⟨g • z,lift_of_simultaneous_zero hn v P ir b _ (by rwa [analyticJ_invariant]) sg only⟩

end OggCES.J0.CongruenceFourier.OpenPlace
