import OggCES.CubicBorelFieldDescent
import OggCES.CubicInertBorelCharacters
import OggCES.CubicRationalCyclicDescent
import OggCES.DyadicDilationSquareDescent

/-! # Cubic descent in the actual principal Fourier fields at an inert prime -/

noncomputable section
namespace OggCES.J0.CubicDescent
open Matrix CongruenceSubgroup CongruenceFourier CubicCharacter DyadicCohomology
open scoped MatrixGroups
attribute [local instance] Units.mulDistribMulActionRight

private theorem cubic_common_level {r M : ℕ} [hp : Fact r.Prime] (hM : 0<M)
    (cop : r.Coprime M) (x b : tower) :
    ∃ e m : ℕ, ∃ _ : 0<e, ∃ hm : 0 < m, M∣m ∧ r.Coprime m ∧
      x∈principalFixed ⟨r^e*m,Nat.mul_pos (pow_pos hp.out.pos _) hm⟩ ∧
      b∈principalFixed ⟨r^e*m,Nat.mul_pos (pow_pos hp.out.pos _) hm⟩ := by
  obtain ⟨a,ha⟩ := exists_principal_fixed x
  obtain ⟨d,hd⟩ := exists_principal_fixed b
  let t := r*M*((a:ℕ)*d)
  have tp : 0<t := Nat.mul_pos (Nat.mul_pos hp.out.pos hM)
    (Nat.mul_pos a.property d.property)
  have dr : r∣t := (dvd_mul_right ..).trans (dvd_mul_right ..)
  have dm : M∣t := (dvd_mul_left ..).trans (dvd_mul_right ..)
  let e := t.factorization r
  let m := ordCompl[r] t
  have split : r^e*m=t := Nat.ordProj_mul_ordCompl_eq_self t r
  have hm := Nat.ordCompl_pos r tp.ne'
  refine ⟨e,m,hp.out.factorization_pos_of_dvd tp.ne' dr,hm,
    Nat.dvd_ordCompl_of_dvd_not_dvd dm (hp.out.coprime_iff_not_dvd.mp cop),Nat.coprime_ordCompl hp.out tp.ne',?_,?_⟩
  · apply principalFixed_le (n:=a) _ ha
    change (a:ℕ)∣r^e*m
    rw [split]
    exact (dvd_mul_right ..).trans (dvd_mul_left ..)
  · apply principalFixed_le (n:=d) _ hd
    change (d:ℕ)∣r^e*m
    rw [split]
    exact (dvd_mul_left ..).trans (dvd_mul_left ..)

private theorem principal_cube_factors {r e M m : ℕ} [Fact r.Prime] [NeZero m]
    (inert : r%3=2) (he : 0<e) (dvd : M∣m) (cop : r.Coprime m)
    (x y : (principalFixed (principalLevel r e m))ˣ)
    (root : y^3=Units.map (principalAction (principalLevel r e m) ModularGroup.T).toMonoidHom x/x)
    (upper : x.val.val ∈ slashFixed (descentSubgroup M r)) :
    ∃ v k : tower, v≠0 ∧ k≠0 ∧ x.val.val=v*k^3 ∧ v∈slashFixed (Gamma0 M) ∧
      k∈slashFixed (descentSubgroup M r) := by
  let n := principalLevel r e m
  let _ : MulSemiringAction (projectiveProduct r e M m) (principalFixed n) :=
    MulSemiringAction.compHom (principalFixed n) (projectiveSlash he dvd cop)
  let _ : FaithfulSMul (projectiveProduct r e M m) (principalFixed n) :=
    ⟨fun h => projectiveSlash_injective he dvd cop (RingEquiv.ext h)⟩
  let actionUnits : MulDistribMulAction (projectiveProduct r e M m) (principalFixed n)ˣ := Units.mulDistribMulActionRight
  let _ : SMul (projectiveProduct r e M m) (principalFixed n)ˣ := actionUnits.toMulAction.toSMul
  have act (g : Gamma0 M) (u : (principalFixed n)ˣ) :
      (levelProjection r e M m g • u : (principalFixed n)ˣ)=Units.map (principalAction n g.val).toMonoidHom u :=
    Units.ext (RingEquiv.congr_fun (projectiveSlash_projection he dvd cop g) u.val)
  have const (q : projectiveProduct r e M m) (s : rootsOfUnity 3 (principalFixed n)) : q • s.val=s.val := by
    obtain ⟨g,rfl⟩ := levelProjection_surjective he dvd cop q
    rw [act]
    apply Units.ext
    apply Subtype.ext
    have eqn : s.val.val.val^3=1 := congrArg (fun t : (principalFixed n)ˣ => t.val.val) ((mem_rootsOfUnity 3 _).mp s.property)
    obtain ⟨c,h,_⟩ := existsUnique_towerScalar eqn
    change modularSlash g.val⁻¹ s.val.val.val=s.val.val.val
    rw [← h,slash_towerScalar]
  have fix (h : borelProduct (r:=r) he M m) : h.val • x=x := by
    obtain ⟨g,eg⟩ := levelProjection_surjective he dvd cop h.val
    rw [← eg,act]
    exact Units.ext (Subtype.ext (upper g.val⁻¹ ((descentSubgroup M r).inv_mem
      ((levelProjection_mem_borel he g).mp (eg ▸ h.property)))))
  have trans : ∃ b : (principalFixed n)ˣ, b^3=levelProjection r e M m (levelTranslation M) • x/x :=
    ⟨y,by rw [act]; exact root⟩
  obtain ⟨v,k,fac,vf,kf⟩ := projective_cube_factor_away_three (by omega) he (NeZero.pos m) dvd cop const
    (inert_borel_character_extension he inert M m (fun a : rootsOfUnity 3 (principalFixed n) => Subtype.ext a.property)) x trans fix
  refine ⟨v.val.val,k.val.val,fun t => v.ne_zero (Subtype.ext t),fun t => k.ne_zero (Subtype.ext t),
    congrArg (fun u : (principalFixed n)ˣ => u.val.val) fac,(projective_fixed_iff he dvd cop v.val).mp
    (fun q => congrArg Units.val (vf q)),?_⟩
  intro g hg
  let t : Gamma0 M := ⟨g⁻¹,(Gamma0 M).inv_mem hg.1⟩
  let h : borelProduct (r:=r) he M m := ⟨levelProjection r e M m t,(levelProjection_mem_borel he t).mpr ((descentSubgroup M r).inv_mem hg)⟩
  have eqn := (act t k).symm.trans (kf h)
  have fixg : modularSlash (g⁻¹)⁻¹ k.val.val=k.val.val := congrArg (fun u : (principalFixed n)ˣ => u.val.val) eqn
  simpa only [inv_inv] using fixg

/-- If x is Borel-invariant and its translation ratio has a cube root
anywhere in the congruence tower, then x = v k³ with v fixed at level M
and k fixed by the original Borel subgroup. The projective factors,
their cubic constants, and the common principal level are constructed. -/
theorem tower_cube_factors_at_inert_prime {r M : ℕ} [hp : Fact r.Prime] (inert : r%3=2)
    (pos : 0 < M) (cop : r.Coprime M) (x : tower) (nx : x≠0)
    (upper : x∈slashFixed (descentSubgroup M r))
    (translation : ∃ b : tower, b^3=modularGroupAction ModularGroup.T x/x) :
    ∃ v k : tower, v≠0 ∧ k≠0 ∧ x=v*k^3 ∧ v∈slashFixed (Gamma0 M) ∧ k∈slashFixed (descentSubgroup M r) := by
  obtain ⟨b,hb⟩ := translation
  have nb : b≠0 := fun z => (div_ne_zero ((map_ne_zero _).mpr nx) nx) (hb.symm.trans (by simp [z]))
  obtain ⟨e,m,he,hm,d,cm,hx,hy⟩ := cubic_common_level pos cop x b
  let _ : NeZero m := ⟨hm.ne'⟩
  let n := principalLevel r e m
  let X : (principalFixed n)ˣ := Units.mk0 ⟨x,hx⟩ (fun t => nx (congrArg Subtype.val t))
  let Y : (principalFixed n)ˣ := Units.mk0 ⟨b,hy⟩ (fun t => nb (congrArg Subtype.val t))
  have trans : Y^3=Units.map (principalAction n ModularGroup.T).toMonoidHom X/X := Units.ext (Subtype.ext hb)
  exact principal_cube_factors inert he d cm X Y trans upper

/-- Specialization to the odd primes congruent to two modulo three. -/
theorem inert_tower_cube_factors {r M : ℕ} [hp : Fact r.Prime] (large : 5≤r) (inert : r%3=2)
    (pos : 0 < M) (cop : r.Coprime M) (x : tower) (nx : x≠0)
    (upper : x∈slashFixed (descentSubgroup M r))
    (translation : ∃ b : tower, b^3=modularGroupAction ModularGroup.T x/x) :
    ∃ v k : tower, v≠0 ∧ k≠0 ∧ x=v*k^3 ∧ v∈slashFixed (Gamma0 M) ∧ k∈slashFixed (descentSubgroup M r) :=
  by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
    exact tower_cube_factors_at_inert_prime inert pos cop x nx upper translation

end OggCES.J0.CubicDescent

