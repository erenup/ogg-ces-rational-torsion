import OggCES.CDTBoundedOrbitPacket

/-! Quantitative growth of the orbit of a bounded packet at a prime dilation. -/

section

noncomputable section

namespace OggCES.CDT.WeakFields

open J0 J0.CongruenceFourier J0.TraceCongruence OggCES.CDT.Ihara CongruenceSubgroup
open scoped MatrixGroups

theorem principalEdgeImage_eq_top_of_joint {n p : ℕ} {Q : Type*} [Group Q]
    (f : Gamma n →* Q) (joint : Function.Surjective (jointEdgeMap (p := p) f)) :
    principalEdgeImage (p := p) f = ⊤ := by
  apply top_unique
  rintro ⟨a,b⟩ _
  obtain ⟨e, he⟩ := joint (a,b,1)
  have red := congrArg (fun v ↦ v.2.2.val) he
  have h₀ := congrArg Prod.fst he
  have h₁ := congrArg (fun v ↦ v.2.1) he
  exact ⟨e, red, Prod.ext h₀ h₁⟩

namespace OrbitPacket

variable {n m p : ℕ} (P : OrbitPacket n m)

/-- The order of the whole finite principal quotient has prime support
contained in the packet's fixed exponent. -/
private theorem quotient_prime {q : ℕ} (hq : q.Prime) (K : PowerKernel n m)
    (div : q ∣ Nat.card (Gamma n ⧸ K.group.subgroupOf (Gamma n))) : q ∣ m := by
  let _ := K.finite
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := Gamma n ⧸ K.group.subgroupOf (Gamma n)) q div
  rw [← hx]
  apply orderOf_dvd_of_pow_eq_one
  induction x using QuotientGroup.induction_on with | _ g
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact K.powers g g.property

theorem step_growth (hn : 0 < n) [Fact p.Prime] (fresh : ¬ p ∣ n) (odd : Odd p)
    (cop : m.Coprime ((p - 1) / 2)) :
    P.size^2 ≤ 2 * (P.step (Fact.out : p.Prime).pos).size ∧
    (Even n → n^2 ∣ p + 1 → (P.step (Fact.out : p.Prime).pos).size = P.size^2) := by
  obtain ⟨K, fixed⟩ := P.exists_kernel hn
  let _ := K.finite
  let Q := Gamma n ⧸ K.group.subgroupOf (Gamma n)
  let f : Gamma n →* Q := QuotientGroup.mk' _
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have finite : Finite Q := inferInstanceAs (Finite (Gamma n ⧸ K.group.subgroupOf (Gamma n)))
  let S := (familyStabilizer P.a).map f
  have stabs : S.comap f = familyStabilizer P.a := by
    apply (Subgroup.comap_map_eq _ _).trans (sup_eq_left.mpr ?_)
    intro x hx
    have h : x.val ∈ K.group := (QuotientGroup.eq_one_iff x).mp hx
    exact (mem_familyStabilizer _ _).mpr (fun i ↦ fixed i h)
  have siz : S.index = P.size := (S.index_comap_of_surjective hf).symm.trans (congrArg Subgroup.index stabs)
  have prime : p.Prime := Fact.out
  have step := P.step_size prime.pos (prime.coprime_iff_not_dvd.mpr fresh).symm f S stabs
  have killed (h : K.group) : f ⟨h.val, K.principal h.property⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
  have copQ : (Nat.card Q).Coprime ((p-1)/2) := by
    by_contra failure
    obtain ⟨q, hq, mc, md⟩ := Nat.Prime.not_coprime_iff_dvd.mp failure
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,quotient_prime hq K mc,md⟩) cop
  have idx := principalEdgeImage_index_dvd_two fresh odd K.principal K.width f hf killed copQ
  constructor
  · rw [← siz, step]
    exact square_index_le_twice S _ idx
  · intro even level
    have copA := copQ.coprime_dvd_left (Subgroup.card_dvd_of_surjective
      (QuotientGroup.mk' (commutator Q)) (QuotientGroup.mk'_surjective (commutator Q)))
    have surj := joint_surjective_of_square_level even level K.principal K.width f hf killed copA
    rw [step, principalEdgeImage_eq_top_of_joint f surj, Subgroup.relIndex_top_right,
      Subgroup.index_prod, siz, pow_two]

end OrbitPacket
end OggCES.CDT.WeakFields
