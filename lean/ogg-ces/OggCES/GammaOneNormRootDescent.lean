import OggCES.GammaOneNormCharacters
import OggCES.GammaOneNormPowerClass
import OggCES.GammaOneRationalRadicals

/-! # Arithmetic descent from a congruence root of the translation quotient -/

noncomputable section
namespace OggCES.J1.Dilation

open CongruenceSubgroup ModularGroup ModularCurve OggCES.J0 CongruenceFourier OggCES.J1.Fourier
open scoped MatrixGroups

/-- Bézout's identity identifies the norm of the remaining n-th power
with an n-th power of a lower invariant. -/
private theorem norm_residual_power {p M n : ℕ} (hp : 0 < p) (hm : 0 < M) (level : p ∣ M)
    (cop : p.Coprime n) (x y : towerˣ) (fixed : x.val ∈ slashFixed (shiftedGammaOne p M))
    (eqn : x = (Units.map (cosetNorm hp hm level) x)^((p^2).gcdA n)*y^n) :
    cosetNorm hp hm level (y.val^n) = ((cosetNorm hp hm level x.val)^((p^2).gcdB n))^n := by
  let d := p^2
  let N := Units.map (cosetNorm hp hm level)
  let v := N x
  have fixedV : v.val ∈ slashFixed (Gamma1 M) := cosetNorm_fixed hp hm level fixed
  have normV : N v = v^d := Units.ext (cosetNorm_of_fixed hp hm level fixedV)
  have actual : v = (v^d)^(d.gcdA n) * N (y^n) := by
    change N x = _
    calc
      _ = N (v^(d.gcdA n)*y^n) := congrArg N eqn
      _ = _ := by rw [map_mul,map_zpow,normV]
  have one : (1:ℤ) = (d:ℤ)*d.gcdA n + d.gcdB n*(n:ℤ) := by
    simpa only [(cop.pow_left 2).gcd_eq_one,Nat.cast_one,mul_comm (d.gcdB n) (n:ℤ),d] using
      Nat.gcd_eq_gcd_ab d n
  have desired : v = (v^d)^(d.gcdA n)*(v^(d.gcdB n))^n := by
    calc
      _ = v^(1:ℤ) := (zpow_one _).symm
      _ = _ := by rw [one,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  have eqU : N (y^n) = (v^(d.gcdB n))^n := mul_left_cancel (actual.symm.trans desired)
  simpa only [N,v,d,Units.coe_map,Units.val_pow_eq_pow_val,Units.val_zpow_eq_zpow_val] using
    congrArg Units.val eqU

/-- The translation radical alone suffices for descent of the modular
power class. The output root is invariant at the original shifted level. -/
theorem exists_fixed_norm_root {p M n : ℕ} [Fact p.Prime] (hm : 0 < M) (level : p ∣ M)
    {k : ℕ} (pk : p*M = p^(k+1)) (hn : 0 < n) (cop : p.Coprime n) (x : towerˣ)
    (fixed : x.val ∈ slashFixed (shiftedGammaOne p M))
    (trans : ∃ b : tower, b^n = modularGroupAction T x.val / x.val) :
    ∃ y : towerˣ, y.val ∈ slashFixed (shiftedGammaOne p M) ∧
      x = (Units.map (cosetNorm (Fact.out : p.Prime).pos hm level) x)^((p^2).gcdA n)*y^n := by
  let hp := (Fact.out : p.Prime).pos
  let v := Units.map (cosetNorm hp hm level) x
  let e := (p^2).gcdA n
  obtain ⟨y,eqn⟩ := exists_tower_norm_root hp hm level hn cop x fixed trans
  have vx : v.val ∈ slashFixed (Gamma1 M) := cosetNorm_fixed hp hm level fixed
  have vh : v.val ∈ slashFixed (shiftedGammaOne p M) := fun g hg ↦ vx g (shifted_le hp hg)
  have fields : x.val = v.val^e * y.val^n := by
    simpa only [Units.val_mul,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val] using
      congrArg Units.val eqn
  have yp : y.val^n = x.val / v.val^e := (eq_div_iff (zpow_ne_zero _ v.ne_zero)).mpr
    ((mul_comm _ _).trans fields.symm)
  have fixY : y.val^n ∈ slashFixed (shiftedGammaOne p M) := yp ▸
    (slashFixed (shiftedGammaOne p M)).div_mem fixed ((slashFixed _).zpow_mem vh e)
  refine ⟨y,fixed_radical_of_norm_power hm level pk hn cop y fixY
    (zpow_ne_zero _ v.ne_zero) ((slashFixed _).zpow_mem vx ((p^2).gcdB n)) ?_,eqn⟩
  exact norm_residual_power hp hm level cop x y fixed eqn

/-- The arithmetic function-field conclusion of prime-power descent.
The explicit lower function is the Bézout power of the degree-p² norm.
The hypothesis supplies the congruence root of the translation quotient. -/
theorem descent_of_translation_root {p M n : ℕ} [Fact p.Prime] [NeZero M] [NeZero (p*M)]
    (level : p ∣ M) {k : ℕ} (pk : p*M = p^(k+1)) (hn : 0 < n) (cop : p.Coprime n)
    (f : (x1FunctionField (p*M))ˣ)
    (trans : ∃ b : tower,
      let x := towerDivide (Fact.out : p.Prime).pos (towerEmbedding (p*M) f.val).val
      b^n = modularGroupAction T x / x) :
    let g := (degeneracyNorm (Fact.out : p.Prime).pos level f.val)^((p^2).gcdA n)
    ∃ c : ℚ, c ≠ 0 ∧ ∃ h : x1FunctionField (p*M), h ≠ 0 ∧
      f.val = (c : x1FunctionField (p*M))*dilationPull (Fact.out : p.Prime).pos g*h^n := by
  let hp := (Fact.out : p.Prime).pos
  let e := (p^2).gcdA n
  let g := (degeneracyNorm hp level f.val)^e
  let emb := (slashFixed (Gamma1 (p*M))).subtype.comp (towerEmbedding (p*M))
  let x := Units.map ((towerDivide hp).comp emb).toMonoidHom f
  have fixed : x.val ∈ slashFixed (shiftedGammaOne p M) :=
    divided_shifted_invariant hp (towerEmbedding (p*M) f.val).property
  obtain ⟨y,fy,hx⟩ := exists_fixed_norm_root (NeZero.pos M) level pk hn cop x fixed trans
  let z := f.val / dilationPull hp g
  have ng : g ≠ 0 := zpow_ne_zero _ (Units.map (degeneracyNorm hp level) f).ne_zero
  have np : dilationPull hp g ≠ 0 := (map_ne_zero _).mpr ng
  have yfixed : towerMultiply hp y.val ∈ slashFixed (Gamma1 (p*M)) := by
    apply (divide_mem_shifted_iff hp _).mp
    rwa [towerDivide_multiply]
  have high : (towerEmbedding (p*M) z).val = (towerMultiply hp y.val)^n := by
    apply (towerDivide hp).injective
    rw [map_pow,towerDivide_multiply]
    change towerDivide hp (emb (f.val / dilationPull hp g)) = _
    rw [map_div₀,map_div₀]
    change x.val / towerDivide hp (towerEmbedding (p*M) (dilationPull hp g)).val = y.val^n
    rw [divide_dilationPull]
    have low : (towerEmbedding M g).val = (cosetNorm hp (NeZero.pos M) level x.val)^e := by
      change ((slashFixed (Gamma1 M)).subtype.comp (towerEmbedding M)) ((degeneracyNorm hp level f.val)^e) = _
      rw [map_zpow₀]
      exact congrArg (·^e) (degeneracyNorm_tower hp level f.val)
    rw [low]
    apply (div_eq_iff (zpow_ne_zero _ (cosetNorm_ne_zero hp (NeZero.pos M) level x.ne_zero))).mpr
    have eqX := congrArg Units.val hx
    simpa only [Units.val_mul,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val,Units.coe_map,
      mul_comm (y.val^n)] using eqX
  obtain ⟨h,c,hc,fac⟩ := Fourier.rational_radical_up_to_scalar hn _ ((map_ne_zero _).mpr y.ne_zero) yfixed z high
  have nh : h ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne',mul_zero] at fac
    exact div_ne_zero f.ne_zero np fac
  refine ⟨c,hc,h,nh,?_⟩
  calc
    f.val = z*dilationPull hp g := (div_mul_cancel₀ _ np).symm
    _ = _ := by rw [fac]; ac_rfl

end OggCES.J1.Dilation

