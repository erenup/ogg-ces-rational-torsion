import OggCES.PaperMainTheorems
import OggCES.CubicTwistEllipticOrders

/-! # The uniform elliptic residue in the cubic factorization -/

noncomputable section
namespace OggCES.J0.CubicDescent
open IsDedekindDomain Polynomial UpperHalfPlane WithZero GlobalTate ComplexFourier CongruenceFourier
  IntegralFourier FourierDivisor CubicCharacter LargePrime TernaryUnits UpstreamModular
open scoped Polynomial
attribute [local instance] GlobalTate.polyAlg GlobalTate.ratAlg GlobalTate.scalarTower
  GlobalTate.finiteField GlobalTate.separable

private theorem j_order {N : ℕ} (np : 0<N) (z : ℍ) :
    -log (interiorValuation np z (functionHom np.ne' (rationalJ N)))=if analyticJ z=0 then 3 else 0 := by
  have coord : functionHom np.ne' (rationalJ N)=polynomialBase ℚ N np.ne' X := by
    apply Subtype.ext
    exact (polynomialBase_X ℚ N np.ne').symm
  rw [coord,interior_polynomial_order np X X_ne_zero separable_X]
  by_cases zero : analyticJ z=0 <;> simp [zero,jIndex]

theorem j_triple_interior {N : ℕ} (np : 0<N) : InteriorMultiple 3 (jUnit N) := by
  intro z
  change (3:ℤ)∣ -log (towerValuation z (rationalFixedEmbedding N (rationalJ N)).val)
  rw [towerValuation_rational np,j_order np z]
  split <;> simp

/-- Away from the simple open zeros of j, triple interior orders already
give triple coarse orders. -/
theorem coarse_triple_away_from_elliptic {N : ℕ} (np : 0<N) (f : Functions N) (inside : InteriorMultiple 3 f)
    (v : HeightOneSpectrum (affineRing ℚ N np.ne')) (nonelliptic : openDivisor np.ne' (jUnit N) v≠1) :
    (3:ℤ)∣openDivisor np.ne' f v := by
  obtain ⟨z,m,pos,_,scale⟩ := OpenPlace.closed_point_lift np v
  have prime : ¬(3:ℤ)∣m := by
    intro three
    obtain ⟨_,_,_,idx⟩ := dilated_index_multiple np np (r:=1) one_pos (by simp) v z m pos scale
    have idp : dilatePoint 1 one_pos z=z := by apply UpperHalfPlane.ext; simp [dilatePoint]
    rw [idp] at idx
    have zero : analyticJ z=0 := by
      by_contra no
      have wrong := three.trans idx
      unfold jIndex at wrong
      rw [if_neg no] at wrong
      split_ifs at wrong <;> norm_num at wrong
    have d : m∣(3:ℤ) := by simpa [jIndex,zero] using idx
    have eqn : m=3 := le_antisymm (Int.le_of_dvd (by decide) d) (Int.le_of_dvd pos three)
    have ord := (scale (functionHom np.ne' (rationalJ N))).symm.trans (j_order np z)
    rw [eqn,if_pos zero] at ord
    apply nonelliptic
    change -log (v.valuation _ (functionHom np.ne' (rationalJ N)))=1
    linarith
  have e := inside z
  change (3:ℤ)∣ -log (towerValuation z (rationalFixedEmbedding N f.toMul.val).val) at e
  rw [towerValuation_rational np,scale] at e
  exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp e).resolve_left prime

/-- The manuscript group Aʲ(N) within the functions with triple interior
orders. A common residue at all order-three elliptic places is precisely
the extra power of j in a rational modular-unit decomposition. -/
theorem elliptic_residues_iff_j_factor {N : ℕ} (np : 0<N) (f : Functions N) (inside : InteriorMultiple 3 f) :
    (∀ v w : HeightOneSpectrum (affineRing ℚ N np.ne'), openDivisor np.ne' (jUnit N) v=1 →
      openDivisor np.ne' (jUnit N) w=1 → (3:ℤ)∣openDivisor np.ne' f v-openDivisor np.ne' f w) ↔
    ∃ (u h : Functions N) (k : ZMod 3), openDivisor np.ne' u=0 ∧ f=u+k.val • jUnit N+3 • h := by
  let _ : NeZero N := ⟨np.ne'⟩
  let ell (v : HeightOneSpectrum (affineRing ℚ N np.ne')) := openDivisor np.ne' (jUnit N) v=1
  constructor
  · intro uniform
    have choose : ∃ k : ZMod 3, ∀ v, ell v → (3:ℤ)∣openDivisor np.ne' f v-k.val := by
      classical
      by_cases ex : ∃ w, ell w
      · obtain ⟨w,hw⟩ := ex
        let k : ZMod 3 := openDivisor np.ne' f w
        refine ⟨k,fun v hv => ?_⟩
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
        have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (uniform v w hv hw)
        simpa only [Int.cast_sub] using d
      · exact ⟨0,fun w hw => (ex ⟨w,hw⟩).elim⟩
    obtain ⟨k,hk⟩ := choose
    let g := f-k.val • jUnit N
    have ig := interior_sub_nsmul inside (j_triple_interior np) k.val
    have allowed : Allowed (openDivisor np.ne') 3 g := by
      apply (openDivisor_multiple_iff np.ne' g 3).mpr
      intro v
      by_cases simple : ell v
      · change (3:ℤ)∣openDivisor np.ne' (f-k.val • jUnit N) v
        rw [map_sub,map_nsmul,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,show openDivisor np.ne' (jUnit N) v=1 from simple,mul_one]
        exact hk v simple
      · exact coarse_triple_away_from_elliptic np g ig v simple
    obtain ⟨D,dD⟩ := allowed
    obtain ⟨u,h,hu,fac⟩ := gammaZero_open_factorization_all_primes N 3 g D dD
    refine ⟨u,h,k,hu,?_⟩
    change f-k.val • jUnit N=u+3 • h at fac
    rw [sub_eq_iff_eq_add.mp fac]
    abel
  · rintro ⟨u,h,k,hu,fac⟩ v w hv hw
    refine ⟨openDivisor np.ne' h v-openDivisor np.ne' h w,?_⟩
    simp only [fac,map_add,map_nsmul,hu,zero_add,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hv,hw,mul_one]
    ring

end OggCES.J0.CubicDescent

