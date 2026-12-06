import OggCES.DyadicPrincipalEigenDescent
import OggCES.TowerMultiplyCoordinate
import Mathlib.Data.Nat.Factorization.Basic

/-! # Geometric descent of a twisted square class under z ↦ rz

A square root of the fractional translation ratio may start at any
congruence level. The proof constructs a common admissible principal
level before applying the finite cohomology calculation. -/

noncomputable section
namespace OggCES.J0.DyadicCohomology
open Matrix CongruenceSubgroup CongruenceFourier
open scoped MatrixGroups

def towerMu : Mu →* towerˣ := (Units.map (principalFixed 1).subtype.toMonoidHom).comp (principalMu 1)

theorem towerMu_expansion (c : Mu) : (towerMu c).val.val=HahnSeries.C (c.val:ℂ) := constantGenerator_val _

private theorem divide_mu {r : ℕ} (hr : 0<r) (c : Mu) : towerDivide hr (towerMu c).val=(towerMu c).val := by
  apply Subtype.ext
  change divideHahn hr (towerMu c).val.val=(towerMu c).val.val
  rw [towerMu_expansion]
  exact HahnSeries.embDomainRingHom_C ..

theorem common_principal_level {r M : ℕ} [hp : Fact r.Prime] (odd : Odd r) (hM : 0<M)
    (cop : r.Coprime M) (x b : tower) :
    ∃ e m : ℕ, ∃ _ : 0<e, ∃ hm : 0 < m, 4*M∣m ∧ r.Coprime m ∧
      x∈principalFixed ⟨r^e*m,Nat.mul_pos (pow_pos hp.out.pos _) hm⟩ ∧
      b∈principalFixed ⟨r^e*m,Nat.mul_pos (pow_pos hp.out.pos _) hm⟩ := by
  obtain ⟨a,ha⟩ := exists_principal_fixed x
  obtain ⟨d,hd⟩ := exists_principal_fixed b
  let t := r*(4*M)*((a:ℕ)*d)
  have tp : 0<t := Nat.mul_pos (Nat.mul_pos hp.out.pos (Nat.mul_pos (by decide) hM))
    (Nat.mul_pos a.property d.property)
  have dr : r∣t := (dvd_mul_right ..).trans (dvd_mul_right ..)
  have dm : 4*M∣t := (dvd_mul_left ..).trans (dvd_mul_right ..)
  have co : r.Coprime (4*M) := Nat.Coprime.mul_right (show r.Coprime 4 by
    simpa using odd.coprime_two_right.pow_right 2) cop
  let e := t.factorization r
  let m := ordCompl[r] t
  have split : r^e*m=t := Nat.ordProj_mul_ordCompl_eq_self t r
  have hm := Nat.ordCompl_pos r tp.ne'
  refine ⟨e,m,hp.out.factorization_pos_of_dvd tp.ne' dr,hm,
    Nat.dvd_ordCompl_of_dvd_not_dvd dm (hp.out.coprime_iff_not_dvd.mp co),Nat.coprime_ordCompl hp.out tp.ne',?_,?_⟩
  · apply principalFixed_le (n:=a) _ ha
    change (a:ℕ)∣r^e*m
    rw [split]
    exact (dvd_mul_right ..).trans (dvd_mul_left ..)
  · apply principalFixed_le (n:=d) _ hd
    change (d:ℕ)∣r^e*m
    rw [split]
    exact (dvd_mul_left ..).trans (dvd_mul_left ..)

/-- From a root anywhere in the tower of the fractional translation
quotient, the eigensquare decomposition descends to level M. -/
theorem descent_of_translation_square {r M : ℕ} [hp : Fact r.Prime] (odd : Odd r)
    (hM : 0<M) (cop : r.Coprime M) (a : tower) (na : a≠0)
    (upper : ∀ g ∈ Gamma0 (r*M), ∃ c : Mu, modularSlash g a=(towerMu c).val*a)
    (root : ∃ y : tower, y^2=rationalShift hp.out.pos a/a) :
    ∃ (v k : tower) (θ : Gamma0 M →* Mu), v≠0 ∧ k≠0 ∧ a=towerMultiply hp.out.pos v*k^2 ∧
      ∀ g : Gamma0 M, modularGroupAction g.val v=(towerMu (θ g)).val*v := by
  let hr := hp.out.pos
  let x := towerDivide hr a
  have nx : x≠0 := (map_ne_zero (towerDivide hr)).mpr na
  obtain ⟨y,hy⟩ := root
  obtain ⟨b,hb⟩ := translated_root_to_parabolic hr hy
  have nb : b≠0 := by
    intro z
    have nz : modularGroupAction ModularGroup.T x/x≠0 :=
      div_ne_zero ((map_ne_zero (modularGroupAction ModularGroup.T)).mpr nx) nx
    exact nz (hb.symm.trans (by simp [z]))
  obtain ⟨e,m,he,hm,levels,cm,hx,bm⟩ := common_principal_level odd hM cop x b
  let _ : NeZero m := ⟨hm.ne'⟩
  let n := principalLevel r e m
  let X : (principalFixed n)ˣ := Units.mk0 ⟨x,hx⟩ (fun h ↦ nx (congrArg Subtype.val h))
  let Y : (principalFixed n)ˣ := Units.mk0 ⟨b,bm⟩ (fun h ↦ nb (congrArg Subtype.val h))
  have trans : Y^2=Units.map (principalAction n ModularGroup.T).toMonoidHom X/X := by
    apply Units.ext
    apply Subtype.ext
    exact hb
  have eig (g : Gamma0 M) (hg : g.val∈descentSubgroup M r) :
      ∃ c : Mu, principalMu n c=Units.map (principalAction n g.val).toMonoidHom X/X := by
    obtain ⟨h,hh,rel⟩ := (mem_descentSubgroup_iff_lift hr.ne' g.val⁻¹).mp ((descentSubgroup M r).inv_mem hg)
    obtain ⟨c,hc⟩ := upper h hh
    refine ⟨c,Units.ext (Subtype.ext ?_)⟩
    change (towerMu c).val=modularSlash g.val⁻¹ (towerDivide hr a)/x
    rw [← divide_slash hr rel,hc,map_mul,divide_mu]
    exact (mul_div_cancel_right₀ _ nx).symm
  obtain ⟨v,k,θ,factor,law⟩ := principal_eigenfunction_times_square odd he ((dvd_mul_left M 4).trans levels)
    ((dvd_mul_right 4 M).trans levels) cm X ⟨Y,trans⟩ eig
  have vk : towerDivide hr a=v.val.val*k.val.val^2 := congrArg (fun u : (principalFixed n)ˣ ↦ u.val.val) factor
  have v0 : v.val.val≠0 := fun h ↦ v.ne_zero (Subtype.ext h)
  have k0 : k.val.val≠0 := fun h ↦ k.ne_zero (Subtype.ext h)
  refine ⟨v.val.val,towerMultiply hr k.val.val,θ.comp (levelProjection r e M m),v0,
    ((map_ne_zero (towerMultiply hr)).mpr k0),?_,fun g ↦ ?_⟩
  · simpa only [towerMultiply_divide,map_mul,map_pow] using congrArg (towerMultiply hr) vk
  · exact congrArg (fun u : (principalFixed n)ˣ ↦ u.val.val) (law g)

end OggCES.J0.DyadicCohomology

