module
public import OggCES.CDTWeakFieldParameter

/-! Remove the rational Fourier denominator and all negative Laurent
exponents in the canonical width-2N coordinate using a power of lambda/16. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT.WeakFields
open OggCES.J0 CDTLambdaCoordinate CongruenceFourier PowerSeries

local instance : CharZero PuiseuxAmbient :=
  charZero_of_injective_ringHom (f := (HahnSeries.C : ℂ →+* PuiseuxAmbient)) HahnSeries.C_injective

theorem embed_expand {h c : ℕ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} (hn : 0 < n) (eqn : n=h*c)
    (A : PowerSeries ℤ) : seriesEmbedding hn (expand c hc.ne' A) = seriesEmbedding hh A := by
  subst n
  change seriesAt hn (map (Int.castRingHom ℂ) (expand c hc.ne' A)) = seriesAt hh _
  rw [map_expand]
  have a := embed_change hh hc (algebraMap (PowerSeries ℂ) Laurent (A.map (Int.castRingHom ℂ)))
  rw [change_series,embed_series] at a
  exact a.trans (embed_series hh _)

theorem integral_after_coordinate_power {N : ℕ} (hn : 0 < N) {x : PuiseuxAmbient}
    (mem : x ∈ boundedGenerators (2*N)) :
    ∃ (d : ℕ+) (k : ℕ) (A : PowerSeries ℤ),
      seriesEmbedding (Nat.mul_pos (by decide : 0 < 2) hn) A = (d:ℕ)*coordinateValue^k*x := by
  obtain ⟨_,_,_,_,_,_,_,h,d,b,S,⟨c,hc⟩,_,rfl⟩ := mem
  let n := 2*N
  have pos : 0 < n := Nat.mul_pos (by decide) hn
  have cp : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ (show 0 < 2*N from pos))
  let e := seriesEmbedding pos
  let q := e X
  let U := expand N hn.ne' (EulerRoot.product fun i ↦ etaExponent 4 exponents (i+1))
  have coord : coordinateValue = q^N * e U := by
    rw [← coordinate_at_width hn,forward,map_mul,expand_X,map_mul,map_pow]
  have qh : (seriesAt h.property X : PuiseuxAmbient) = q^c := by
    have eX := embed_expand h.property cp pos hc (X : PowerSeries ℤ)
    rw [expand_X,map_pow] at eX
    simpa only [e,q,seriesEmbedding,RingHom.comp_apply,map_X] using eX.symm
  have qa : q ≠ 0 := by
    change seriesAt pos (map (Int.castRingHom ℂ) X) ≠ 0
    rw [map_X]
    exact (map_ne_zero_iff _ (series_injective pos)).2 X_ne_zero
  have dn : (d:ℕ) ≠ 0 := d.property.ne'
  have dc : ((d:ℕ) : PuiseuxAmbient) ≠ 0 := Nat.cast_ne_zero.mpr dn
  let k := c*(-b).toNat
  let a : ℤ := (N:ℤ)*k + c*b
  have a0 : 0 ≤ a := by
    dsimp [a,k]
    have ni : (1:ℤ) ≤ N := by exact_mod_cast hn
    have lo : -b ≤ ((-b).toNat : ℤ) := Int.self_le_toNat _
    nlinarith [mul_nonneg (show 0 ≤ (N:ℤ)-1 by omega)
      (mul_nonneg (Int.natCast_nonneg c) (Int.natCast_nonneg (-b).toNat)),
      mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg c)]
  refine ⟨d,k,X^a.toNat * U^k * expand c cp.ne' S,?_⟩
  change e _ = _
  rw [map_mul,map_mul,map_pow,map_pow,show e X = q from rfl,
    show e (expand c cp.ne' S) = seriesAt h.property (S.map (Int.castRingHom ℂ)) from embed_expand h.property cp pos hc S,
    coord,qh,mul_pow]
  have ep : q^a.toNat = (q^N)^k * (q^c)^b := by
    rw [← zpow_natCast,Int.toNat_of_nonneg a0,show a=(N:ℤ)*k+c*b from rfl,zpow_add₀ qa,
      zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast]
  rw [ep]
  field_simp

end OggCES.CDT.WeakFields
