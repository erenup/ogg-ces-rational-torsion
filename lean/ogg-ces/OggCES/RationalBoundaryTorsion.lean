import OggCES.CompactBoundaryHecke

/-! The rational principal eta divisors have full boundary rank as soon
as there are at most as many rational boundary points as divisors of N.
The auxiliary prime 5 detects independence over ℤ. -/

section
noncomputable section
namespace OggCES.J0.CompactHecke
open AlgebraicGeometry Function GlobalTate NormalizedCharts CompactWeil IntegralFourier
  RationalUnit PadicDisc FourierDivisor
set_option maxHeartbeats 800000
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {N : ℕ} (hn : 0<N)
local notation "D" => Weil (model ℚ N hn.ne')

abbrev BoundaryPoints := {P : closedPoints (model ℚ N hn.ne') // P.val ∉ Set.range (affineOpen ℚ N hn.ne')}

instance boundaryPoints_finite : Finite (BoundaryPoints hn) := by
  let : Algebra ℚ (field ℚ N hn.ne') := (field ℚ N hn.ne').toSubalgebra.algebra
  let R := reciprocalChart ℚ N hn.ne'
  let : IsDedekindDomain R := CompactChart.dedekind true ℚ N hn.ne'
  let t : R := normalizedCoordinate ℚ (parameter ℚ N hn.ne')⁻¹
  have nt : t≠0 := fun h ↦ (inv_ne_zero (parameter_ne_zero ℚ N hn.ne')) (congrArg Subtype.val h)
  let S := {v : IsDedekindDomain.HeightOneSpectrum R | t ∈ v.asIdeal}
  have fin : S.Finite := (Ideal.finite_factors (I:=Ideal.span {t}) (by simpa [Ideal.span_singleton_eq_bot] using nt)).subset
    (fun v hv ↦ Ideal.dvd_span_singleton.mpr hv)
  let := fin.to_subtype
  let f (v : S) : BoundaryPoints hn := ⟨inversePoint ℚ N hn.ne' v.val,(boundary_iff ℚ N hn.ne' v.val).mpr v.property⟩
  apply Finite.of_surjective f
  rintro ⟨P,hP⟩
  obtain ⟨v,rfl⟩ := exists_inversePoint ℚ N hn.ne' P hP
  exact ⟨⟨v,(boundary_iff ℚ N hn.ne' v).mp hP⟩,rfl⟩

def boundaryCoordinates : (toOpen hn).ker →+ (BoundaryPoints hn → ℤ) where
  toFun b P := b.val P.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem boundaryCoordinates_injective : Injective (boundaryCoordinates hn) := by
  intro b c h
  apply Subtype.ext
  ext P
  by_cases inside : P.val ∈ Set.range (affineOpen ℚ N hn.ne')
  · obtain ⟨v,rfl⟩ := (in_finite_chart_iff ℚ N hn.ne' P).mpr inside
    exact (DFunLike.congr_fun b.property v).trans (DFunLike.congr_fun c.property v).symm
  · exact congrFun h ⟨P,inside⟩

private theorem section_open (z : ℤ) : toOpen hn (sectionDegree ℚ N hn.ne' z)=0 := by
  ext v
  apply Finsupp.single_eq_of_ne
  intro eqn
  exact infinity_outside ℚ N hn.ne' (by
    rw [← eqn]; exact (in_finite_chart_iff ℚ N hn.ne' _).mp ⟨v,rfl⟩)

private def levelIndex : LevelDivisors N := ⟨N,Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩⟩
private def delta (s : LevelDivisors N) (n : ℕ) : ZMod 5 :=
  if n=N then 0 else if n=s.val then 1 else 0

private theorem eta_exists (s : LevelDivisors N) :
    ∃ f : Functions N, openDivisor hn.ne' f=0 ∧
      ∀ n>0, rationalFourierPattern 5 N f n=delta s (n.gcd N) :=
  realize_eta_pattern hn (by decide) (delta s) (by simp [delta])

private def eta (s : LevelDivisors N) := (eta_exists hn s).choose

private def etaSum : (LevelDivisors N → ℤ) →+ Functions N where
  toFun z := ∑ s, z s • eta hn s
  map_zero' := by simp
  map_add' z w := by simp [add_zsmul,Finset.sum_add_distrib]

private theorem eta_open (z : LevelDivisors N → ℤ) : openDivisor hn.ne' (etaSum hn z)=0 := by
  change openDivisor hn.ne' (∑ s, z s • eta hn s)=0
  simp only [map_sum,map_zsmul,eta,fun s ↦ (eta_exists hn s).choose_spec.1,smul_zero,Finset.sum_const_zero]

private theorem eta_pattern (z : LevelDivisors N → ℤ) (s : LevelDivisors N) (hs : s.val≠N) :
    rationalFourierPattern 5 N (etaSum hn z) s.val=(z s : ZMod 5) := by
  classical
  change rationalFourierPattern 5 N (∑ t, z t • eta hn t) s.val=_
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  have ev (t : LevelDivisors N) : rationalFourierPattern 5 N (eta hn t) s.val=if s=t then 1 else 0 := by
    have e := (eta_exists hn t).choose_spec.2 s.val (Nat.pos_of_mem_divisors s.property)
    change rationalFourierPattern 5 N (eta hn t) s.val=delta t (s.val.gcd N) at e
    rw [Nat.gcd_eq_left (Nat.dvd_of_mem_divisors s.property),delta,if_neg hs] at e
    rw [e]
    by_cases st : s=t
    · rw [st]; simp only [ite_true]
    · rw [if_neg st,if_neg (fun h ↦ st (Subtype.ext h))]
  simp [ev,zsmul_eq_mul]

private def lattice : (LevelDivisors N → ℤ) →+ (toOpen hn).ker :=
  (((RationalLevel.principal hn).comp (etaSum hn)) + (sectionDegree ℚ N hn.ne').comp (Pi.evalAddMonoidHom _ (levelIndex hn))).codRestrict _ (by
    intro z
    change toOpen hn (RationalLevel.principal hn (etaSum hn z)+sectionDegree ℚ N hn.ne' (z (levelIndex hn)))=0
    rw [map_add,principal_open,eta_open,section_open,add_zero])

private theorem lattice_degree (z : LevelDivisors N → ℤ) : deg hn (lattice hn z).val=z (levelIndex hn) := by
  change deg hn (RationalLevel.principal hn (etaSum hn z)+sectionDegree ℚ N hn.ne' (z (levelIndex hn)))=_
  rw [map_add,principal_deg,zero_add]
  exact degree_section ℚ N hn.ne' _

private theorem kernel_five (z : LevelDivisors N → ℤ) (zero : lattice hn z=0) (s : LevelDivisors N) :
    (5:ℤ)∣z s := by
  have last : z (levelIndex hn)=0 := (lattice_degree hn z).symm.trans (by rw [zero]; exact map_zero (deg hn))
  by_cases eqn : s.val=N
  · have e : s=levelIndex hn := Subtype.ext eqn
    rw [e,last]; exact dvd_zero _
  · have van := congrArg Subtype.val zero
    change RationalLevel.principal hn (etaSum hn z)+sectionDegree ℚ N hn.ne' (z (levelIndex hn))=0 at van
    rw [last,map_zero,add_zero] at van
    have e := congrFun (RationalLevel.pattern_of_compact_principal_zero (ℓ:=5) hn _ van) s.val
    rw [eta_pattern hn z s eqn] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp e

private theorem lattice_injective : Injective (lattice hn) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have powers (k : ℕ) (y : LevelDivisors N → ℤ) (hy : lattice hn y=0) (s : LevelDivisors N) : (5:ℤ)^k ∣ y s := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      choose h eqn using kernel_five hn y hy
      have fac : y=(5:ℤ) • h := funext eqn
      have ker : lattice hn h=0 := by
        rw [fac,map_zsmul] at hy
        apply Subtype.ext
        ext P
        have eq := DFunLike.congr_fun (congrArg Subtype.val hy) P
        change (5:ℤ) • ((lattice hn h).val P)=0 at eq
        rw [zsmul_eq_mul,Int.cast_ofNat] at eq
        exact (mul_eq_zero.mp eq).resolve_left (by decide)
      obtain ⟨v,hv⟩ := ih h ker
      exact ⟨v,by rw [eqn s,hv,pow_succ]; ring⟩
  ext s
  by_contra nz
  obtain ⟨k,big⟩ := pow_unbounded_of_one_lt (z s).natAbs (by decide : 1<(5:ℕ))
  have div : (5:ℕ)^k∣(z s).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (powers k z hz s)
  exact big.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) div)

theorem boundary_card_ge_divisors : N.divisors.card ≤ Nat.card (BoundaryPoints hn) := by
  classical
  let _ := Fintype.ofFinite (BoundaryPoints hn)
  let f := ((boundaryCoordinates hn).comp (lattice hn)).toIntLinearMap
  have inj : Injective f := (boundaryCoordinates_injective hn).comp (lattice_injective hn)
  have le := Submodule.finrank_le f.range
  rw [← (LinearEquiv.ofInjective f inj).finrank_eq,Module.finrank_pi,Module.finrank_pi] at le
  simpa [Nat.card_eq_fintype_card] using le

theorem boundary_torsion_of_card_le
    (bound : Nat.card (BoundaryPoints hn) ≤ N.divisors.card)
    (b : D) (degreeB : deg hn b=0) (openB : toOpen hn b=0) : IsOfFinAddOrder (toClass hn b) := by
  classical
  let _ := Fintype.ofFinite (BoundaryPoints hn)
  let f := ((boundaryCoordinates hn).comp (lattice hn)).toIntLinearMap
  have inj : Injective f := (boundaryCoordinates_injective hn).comp (lattice_injective hn)
  have rank : Module.finrank ℤ f.range=Module.finrank ℤ (BoundaryPoints hn → ℤ) := by
    apply le_antisymm (Submodule.finrank_le _)
    rw [← (LinearEquiv.ofInjective f inj).finrank_eq,Module.finrank_pi,Module.finrank_pi]
    simpa [Nat.card_eq_fintype_card] using bound
  let _ := f.range.finiteQuotientOfFreeOfRankEq rank
  let m := Nat.card ((BoundaryPoints hn → ℤ) ⧸ f.range)
  let B : (toOpen hn).ker := ⟨b,openB⟩
  have zero : f.range.mkQ (m • boundaryCoordinates hn B)=0 := by rw [map_nsmul]; exact card_nsmul_eq_zero'
  obtain ⟨z,eqn⟩ := (Submodule.Quotient.mk_eq_zero f.range).mp zero
  have coord : lattice hn z=m • B := boundaryCoordinates_injective hn (eqn.trans (map_nsmul (boundaryCoordinates hn) m B).symm)
  have last : z (levelIndex hn)=0 := (lattice_degree hn z).symm.trans (by
    rw [coord]; change deg hn (m • b)=0; rw [map_nsmul,degreeB,smul_zero])
  have principal := congrArg Subtype.val coord
  change RationalLevel.principal hn (etaSum hn z)+sectionDegree ℚ N hn.ne' (z (levelIndex hn))=m • b at principal
  rw [last,map_zero,add_zero] at principal
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨m,Nat.card_pos,?_⟩
  rw [← map_nsmul,← principal]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [← principal_range hn]
  exact ⟨_,rfl⟩

theorem goodHeckeDivisibility_of_boundary_count {ℓ : ℕ} [Fact ℓ.Prime]
    (bound : ∀ {L} (hL : 0<L), Nat.card (BoundaryPoints hL) ≤ L.divisors.card)
    (primary : ∀ {L q} (hL : 0<L) (hq : q.Prime), ¬q∣L → ∀ (d : Weil (model ℚ L hL.ne')) (k : ℕ),
      ℓ^k • toClass hL d=0 → classOp hL hq.ne_zero (toClass hL d)=(q+1) • toClass hL d) :
    RationalLevel.GoodHeckeDivisibility ℓ :=
  goodHeckeDivisibility_of_torsion (fun hL ↦ boundary_torsion_of_card_le hL (bound hL)) primary

end OggCES.J0.CompactHecke
