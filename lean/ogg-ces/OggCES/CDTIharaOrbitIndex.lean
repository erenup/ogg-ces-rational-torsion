import OggCES.CDTIharaPairCSP
import OggCES.CDTIharaBorel
import OggCES.CDTKummerPrincipalActions

/-! The two monodromy coordinates on the extra principal level have index
at most two for primes with half-period prime to the monodromy order. -/

section

noncomputable section

namespace OggCES.CDT.WeakFields

open J0 J0.CongruenceFourier J0.TraceCongruence OggCES.CDT.Ihara CongruenceSubgroup
open scoped MatrixGroups

def edgePair {n p : ℕ} {Q : Type*} [Group Q] (f : Gamma n →* Q) : edge n p →* Q × Q :=
  (f.comp (vertexMap false)).prod (f.comp (vertexMap true))

/-- The image of the two coordinates when the first vertex reduces to the identity modulo p. -/
def principalEdgeImage {n p : ℕ} {Q : Type*} [Group Q] (f : Gamma n →* Q) : Subgroup (Q × Q) :=
  (edgeReduction n p).ker.map (edgePair f)

theorem principalEdgeImage_index_dvd_period {n p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (ker : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1) :
    (principalEdgeImage (p := p) f).index ∣ p - 1 := by
  have incl : (edgeDiagonal n p).ker.map (edgePair f) ≤ principalEdgeImage (p := p) f := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨u, h0, h1, red⟩ := lift_unipotent_edge hp hH width f ker e he
    refine ⟨u⁻¹ * e, ?_, ?_⟩
    · change edgeReduction n p (u⁻¹ * e) = 1
      rw [map_mul, map_inv, red, inv_mul_cancel]
    · have kill : edgePair (p := p) f u = 1 := Prod.ext h0 h1
      rw [map_mul, map_inv, kill, inv_one, one_mul]
  have both : Function.Surjective (edgePair (p := p) f) := pair_surjective hp hH width f hf ker
  apply (Subgroup.index_dvd_of_le incl).trans
  apply ((edgeDiagonal n p).ker.index_map_dvd both).trans
  rw [Subgroup.index_ker]
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using
    (edgeDiagonal n p).range.card_subgroup_dvd_card

theorem principalEdgeImage_index_dvd_two {n p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ n)
    (odd : Odd p) {H : Subgroup SL(2, ℤ)} (hH : H ≤ Gamma n) (width : cuspWidth H ∣ n)
    {Q : Type*} [Group Q] [Finite Q] (f : Gamma n →* Q) (hf : Function.Surjective f)
    (ker : ∀ h : H, f ⟨h.val, hH h.property⟩ = 1)
    (cop : (Nat.card Q).Coprime ((p - 1) / 2)) :
    (principalEdgeImage (p := p) f).index ∣ 2 := by
  let L := principalEdgeImage (p := p) f
  have cd : L.index ∣ Nat.card Q * Nat.card Q := by
    simpa only [Nat.card_prod] using L.index_dvd_card
  have hh := (cop.mul_left cop).coprime_dvd_left cd
  apply hh.dvd_of_dvd_mul_left
  have eqn : (p - 1) / 2 * 2 = p - 1 := by obtain ⟨k, hk⟩ := odd; omega
  rw [eqn]
  exact principalEdgeImage_index_dvd_period hp hH width f hf ker

/-- The first vertex maps the kernel of reduction onto the next principal group. -/
def primeLevelFirst {n p : ℕ} (cop : n.Coprime p) :
    (edgeReduction n p).ker →* Gamma (n * p) where
  toFun e := ⟨e.val.val.1.val, by
    rw [← principal_inf_coprime cop]
    exact ⟨e.val.val.1.property, Gamma_mem'.mpr e.property⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem primeLevelFirst_surjective {n p : ℕ} (hp : 0 < p) (cop : n.Coprime p) :
    Function.Surjective (primeLevelFirst cop) := by
  intro g
  have left : g.val ∈ Gamma n := gamma_anti (dvd_mul_right n p) g.property
  have right : g.val ∈ Gamma p := gamma_anti (dvd_mul_left p n) g.property
  obtain ⟨u, hu, rel⟩ := PrincipalActions.dilation_pair hp g.property
  let e : edge n p := ⟨(⟨g.val, left⟩, ⟨u, hu⟩), rel⟩
  exact ⟨⟨e, Gamma_mem'.mp right⟩, rfl⟩

/-- Restricting a product action to a subgroup of index at most two
loses at most a factor of two in the orbit size. -/
theorem square_index_le_twice {Q : Type*} [Group Q] [Finite Q]
    (S : Subgroup Q) (L : Subgroup (Q × Q)) (two : L.index ∣ 2) :
    S.index ^ 2 ≤ 2 * (S.prod S).relIndex L := by
  have inc : (S.prod S).index ∣ (S.prod S ⊓ L).index := Subgroup.index_dvd_of_le inf_le_left
  have lo := Nat.le_of_dvd (show 0 < (S.prod S ⊓ L).index from Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) inc
  have idx : (S.prod S ⊓ L).index = (S.prod S).relIndex L * L.index := by
    rw [← Subgroup.relIndex_mul_index (show S.prod S ⊓ L ≤ L from inf_le_right),
      Subgroup.inf_relIndex_right]
  rw [idx, Subgroup.index_prod] at lo
  rw [pow_two, Nat.mul_comm 2]
  exact lo.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide : 0 < 2) two))

end OggCES.CDT.WeakFields
