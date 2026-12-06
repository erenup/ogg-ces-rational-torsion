import OggCES.GammaOneGoodHeckeBranches
import OggCES.IntegralFourierCyclotomicNorm

/-! # The q-expansion of the good Hecke product on X₁(N) as a cyclotomic norm -/

noncomputable section
namespace OggCES.J1.GoodHecke

open ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open IntegralFourier ModularGroup

variable {N r : ℕ} [Fact r.Prime] (cop : r.Coprime N)
local notation "hr" => (Fact.out (p := r.Prime))

private theorem embedding_expansion [NeZero N] (f : x1FunctionField N) :
    (towerEmbedding N f).val.val = embedAt one_pos (specialize ℂ (fraction N f)) :=
  (hahn_fraction N f).symm

private theorem width_change (x : K) :
    embedAt (hr).pos (specialize ℂ (substitute r (hr).ne_zero x)) = embedAt one_pos (specialize ℂ x) := by
  rw [specialize_substitute_complex (hr).pos]
  simpa only [one_mul] using (embed_change (w := 1) one_pos (hr).pos (specialize ℂ x))

private theorem divided_expansion [NeZero N] (f : x1FunctionField N) :
    (towerDivide (hr).pos (towerEmbedding N f).val).val = embedAt (hr).pos (specialize ℂ (fraction N f)) := by
  change divideHahn (hr).pos (towerEmbedding N f).val.val = _
  rw [embedding_expansion,divideHahn_embed]
  simp only [one_mul]

private theorem multiplied_expansion [NeZero N] (f : x1FunctionField N) :
    (towerMultiply (hr).pos (towerEmbedding N f).val).val =
      embedAt one_pos (specialize ℂ (substitute r (hr).ne_zero (fraction N f))) := by
  apply (divideHahn (hr).pos).injective
  change (towerDivide (hr).pos (towerMultiply (hr).pos (towerEmbedding N f).val)).val = _
  rw [towerDivide_multiply,embedding_expansion,divideHahn_embed]
  simpa only [one_mul] using (width_change (r := r) (fraction N f)).symm

private def phase (r : ℕ) (pos : 0 < r) : ℂˣ :=
  Units.mk0 (RationalTranslation.phase r) ((RationalTranslation.phase_primitive pos).ne_zero pos.ne')

private theorem branch_expansion [NeZero N] (f : x1FunctionField N) (j : ℕ) :
    (modularSlash (T ^ (j : ℤ)) (towerDivide (hr).pos (towerEmbedding N f).val)).val =
      embedAt (hr).pos (rotateFraction (phase r (hr).pos ^ j) (fraction N f)) := by
  rw [DyadicCharacter.slashT_val,divided_expansion]
  change twistEquiv (translationCharacter ^ (j : ℤ)) _ = _
  rw [embed_rotate,rotateFraction_complex]
  simp only [unitAt,phase,zpow_natCast]

private theorem product_residues {M : Type*} [CommMonoid M] (h : ℕ → M) :
    ∏ j : ZMod r, h j.val = ∏ j ∈ Finset.range r, h j := by
  cases r with
  | zero => exact False.elim (Nat.not_prime_zero Fact.out)
  | succ k => exact Fin.prod_univ_eq_prod_range h (k+1)

/-- After removing the dilated diamond factor and substituting qʳ, the remaining
integral Fourier fraction is the exact product over the r-th roots of unity. -/
theorem complex_norm_identity [NeZero N] (f : (x1FunctionField N)ˣ) :
    let d := fraction N (Diamond.pullback N (ZMod.unitOfCoprime r cop) f.val)
    let t := fraction N (onFunctions cop f.val)
    specialize ℂ (substitute r (hr).ne_zero (t / substitute r (hr).ne_zero d)) =
      ∏ j ∈ Finset.range r, rotateFraction (phase r (hr).pos ^ j) (fraction N f.val) := by
  let g := Diamond.pullback N (ZMod.unitOfCoprime r cop) f.val
  let t := fraction N (onFunctions cop f.val)
  let b := substitute r (hr).ne_zero (fraction N g)
  let c (j : ℕ) := rotateFraction (phase r (hr).pos ^ j) (fraction N f.val)
  change specialize ℂ (substitute r (hr).ne_zero (t/b)) = ∏ j ∈ Finset.range r, c j
  have raw := congrArg (Subfield.subtype tower) (tower_onFunctions cop f.val)
  change (towerEmbedding N (onFunctions cop f.val)).val.val = _ at raw
  rw [embedding_expansion,map_mul,map_prod] at raw
  have expression : embedAt one_pos (specialize ℂ t) =
      embedAt one_pos (specialize ℂ b) * ∏ j : ZMod r, embedAt (hr).pos (c j.val) := by
    calc
      _ = _ := raw
      _ = _ := by
        apply congrArg₂ (· * ·)
        · exact multiplied_expansion g
        · exact Finset.prod_congr rfl (fun j _ ↦ branch_expansion f.val j.val)
  have nb : b ≠ 0 := (map_ne_zero (substitute r (hr).ne_zero)).mpr
    ((map_ne_zero (fraction N)).mpr ((map_ne_zero (Diamond.pullback N _)).mpr f.ne_zero))
  apply (embedAt (hr).pos).injective
  rw [width_change,map_div₀,map_div₀,expression,map_prod,← product_residues (r := r)]
  exact mul_div_cancel_left₀ _ ((map_ne_zero (embedAt one_pos)).mpr ((map_ne_zero (specialize ℂ)).mpr nb))

/-- The Euler exponents of the good-prime Hecke product on the arithmetic curve
are Uᵣ on f and Bᵣ on the diamond translate. This includes the residue characteristic r. -/
theorem hecke_pattern [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime] (f : (x1FunctionField N)ˣ) :
    Fourier.pattern N ℓ (.ofMul (Units.map (onFunctions cop) f)) =
      patternU r (Fourier.pattern N ℓ (.ofMul f)) + patternB r (Fourier.pattern N ℓ
        (.ofMul (Units.map (Diamond.pullback N (ZMod.unitOfCoprime r cop)).toMonoidHom f))) := by
  let d := Units.map (Diamond.pullback N (ZMod.unitOfCoprime r cop)).toMonoidHom f
  let e := Units.map (fraction N).toMonoidHom
  let t := e (Units.map (onFunctions cop) f)
  let b := Units.map (substitute r (hr).ne_zero).toMonoidHom (e d)
  let spec := Units.map (specialize ℤ_[ℓ]).toMonoidHom
  have norm := norm_at_prime_of_complex_product (ℓ := ℓ) hr (phase r (hr).pos)
    (RationalTranslation.phase_primitive (hr).pos) (e f) (t/b) (by
      rw [Units.val_div_eq_div_val]
      exact complex_norm_identity cop f)
  have scaled : spec b = Units.map (Weierstrass.expandFrac ℓ r (hr).ne_zero).toMonoidHom (spec (e d)) :=
    Units.ext (specialize_substitute ℓ r (hr).ne_zero (e d).val)
  have localHecke : spec t = Weierstrass.heckeFrac r hr (spec (e f)) (spec (e d)) := by
    change spec (t/b) = _ at norm
    rw [map_div] at norm
    rw [Weierstrass.heckeFrac,← scaled,← norm,div_mul_cancel]
  change Weierstrass.pattern ℓ (.ofMul (spec t)) = _
  rw [localHecke]
  exact Weierstrass.pattern_heckeFrac r hr _ _

end OggCES.J1.GoodHecke

