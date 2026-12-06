module

public import OggCES.ValuationCenter
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! Orders over a principal open are computed by the original Dedekind
valuation, on any chosen fraction field. -/

@[expose] public section
noncomputable section

namespace OggCES.J0.CompactWeil

open IsDedekindDomain WithZero

theorem valuation_localization {R S K : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S] (q : HeightOneSpectrum R)
    [IsLocalization.AtPrime S q.asIdeal] [Field K] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [IsFractionRing R K] [IsFractionRing S K] :
    (IsDiscreteValuationRing.maximalIdeal S).valuation K = q.valuation K := by
  let m := IsDiscreteValuationRing.maximalIdeal S
  let w := m.valuation K
  have bounded (r : R) : w (algebraMap R K r) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply R S]
    exact m.valuation_le_one _
  obtain ⟨π,hπ⟩ := m.valuation_exists_uniformizer' K
  obtain ⟨⟨t,z⟩,ht⟩ := IsLocalization.surj q.asIdeal.primeCompl π
  have hz : w (algebraMap S K (algebraMap R S z.val)) = 1 := by
    rw [show w = m.valuation K from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    exact fun h ↦ z.property ((IsLocalization.AtPrime.to_map_mem_maximal_iff S q.asIdeal _).mp h)
  have simple : w (algebraMap R K t) = WithZero.exp (-1 : ℤ) := by
    rw [IsScalarTower.algebraMap_apply R S,← ht,map_mul,map_mul,hz,mul_one]
    exact hπ
  obtain ⟨p,hp,-⟩ := DiscCenter.existsUnique_center w bounded t simple
  have ep : p = q := by
    apply HeightOneSpectrum.ext
    ext z
    rw [← p.valuation_lt_one_iff_mem (K := K),← hp]
    change w (algebraMap R K z) < 1 ↔ _
    rw [IsScalarTower.algebraMap_apply R S,
      show w = m.valuation K from rfl,m.valuation_lt_one_iff_mem]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff S q.asIdeal _
  exact hp.trans (congrArg (HeightOneSpectrum.valuation K) ep)

theorem valuation_change_fractionField {R K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Field L] [Algebra R K] [Algebra R L] [IsFractionRing R K] [IsFractionRing R L]
    (v : HeightOneSpectrum R) (f : K →+* L) (comm : ∀ a : R, f (algebraMap R K a) = algebraMap R L a)
    (x : K) : v.valuation L (f x) = v.valuation K x := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [map_div₀,comm,HeightOneSpectrum.valuation_of_algebraMap]

theorem ordFrac_equiv {A B K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    (e : A ≃+* B) (g : K ≃+* L)
    (comm : ∀ a : A, g (algebraMap A K a) = algebraMap B L (e a)) (x : K) :
    Ring.ordFrac B (g x) = Ring.ordFrac A x := by
  have base (a : A) : Ring.ordFrac B (algebraMap B L (e a)) = Ring.ordFrac A (algebraMap A K a) := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit a ha => rw [Ring.ordFrac_of_isUnit (ha.map e),Ring.ordFrac_of_isUnit ha]
    | mul a z _ hz ih =>
      simp only [map_mul,ih]
      rw [Ring.ordFrac_irreducible ((MulEquiv.irreducible_iff e).mpr hz),Ring.ordFrac_irreducible hz]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  simp only [map_div₀,comm,base]

end OggCES.J0.CompactWeil
