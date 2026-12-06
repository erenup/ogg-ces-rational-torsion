module

public import OggCES.WohlfahrtWidth
public import Mathlib.Data.Nat.Factorization.Basic

/-! The cubic lower bound for the principal-level indices used in CDT.
A positive proportion of the integer columns in the n-by-n square are
coprime. Each such column gives n distinct matrices modulo n. -/
@[expose] public section
noncomputable section
namespace OggCES.CDT
open Finset CongruenceSubgroup ModularGroup
open scoped MatrixGroups

def primitiveColumns (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun x ↦ (x.1+1).Coprime (x.2+1)

private theorem sum_reciprocals (n : ℕ) :
    ∑ k ∈ range n, 1/((k:ℝ)+2)^2 ≤ 3/4 := by
  cases n with
  | zero => norm_num
  | succ m =>
    suffices ∑ k ∈ range (m+1), 1/((k:ℝ)+2)^2 ≤ 3/4 - 1/((m:ℝ)+2) by
      linarith [show (0:ℝ) ≤ 1/((m:ℝ)+2) by positivity]
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ]
      push_cast
      have pos : 0 < (m:ℝ)+2 := by positivity
      have pos' : 0 < (m:ℝ)+1+2 := by positivity
      have h : 1/((m:ℝ)+1+2)^2 ≤ 1/((m:ℝ)+2) - 1/((m:ℝ)+1+2) := by
        field_simp
        nlinarith
      linarith

theorem primitive_columns_lower (n : ℕ) : n^2 ≤ 4*(primitiveColumns n).card := by
  classical
  let square := (range n) ×ˢ (range n)
  let bad := square.filter fun x ↦ ¬(x.1+1).Coprime (x.2+1)
  let multiples (k : ℕ) := (range n).filter fun i ↦ k+2 ∣ i+1
  have cover : bad ⊆ (range n).biUnion fun k ↦ multiples k ×ˢ multiples k := by
    intro x hx
    obtain ⟨mem,ne⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp mem
    have nd : (x.1+1).gcd (x.2+1) ≠ 1 := ne
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd nd
    have ha := div.trans (Nat.gcd_dvd_left _ _)
    have hb := div.trans (Nat.gcd_dvd_right _ _)
    have le := Nat.le_of_dvd (Nat.succ_pos x.1) ha
    have lt := mem_range.mp hx
    have eqn : p-2+2 = p := Nat.sub_add_cancel hp.two_le
    exact mem_biUnion.mpr ⟨p-2,mem_range.mpr (by omega),mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,eqn ▸ ha⟩,mem_filter.mpr ⟨hy,eqn ▸ hb⟩⟩⟩
  have count : bad.card ≤ ∑ k ∈ range n, (n/(k+2))^2 := by
    apply (card_le_card cover).trans
    simpa only [card_product,multiples,Nat.card_multiples,← sq] using
      (card_biUnion_le (s := range n) (t := fun k ↦ multiples k ×ˢ multiples k))
  have bound : ((bad.card):ℝ) ≤ (n:ℝ)^2*(3/4) := by
    calc
      _ ≤ ∑ k ∈ range n, ((n/(k+2):ℕ):ℝ)^2 := by exact_mod_cast count
      _ ≤ ∑ k ∈ range n, (n:ℝ)^2*(1/((k:ℝ)+2)^2) := by
        apply sum_le_sum
        intro k _
        have h : ((n/(k+2):ℕ):ℝ) ≤ n/((k:ℝ)+2) := by
          apply (le_div_iff₀ (by positivity)).mpr
          exact_mod_cast Nat.div_mul_le_self n (k+2)
        simpa [div_eq_mul_inv,mul_pow] using pow_le_pow_left₀ (by positivity) h 2
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_reciprocals n) (by positivity)
  have split : (primitiveColumns n).card + bad.card = n^2 := by
    simpa only [primitiveColumns,bad,square,card_product,card_range,sq] using
      (card_filter_add_card_filter_not (s := square) (p := fun x ↦ (x.1+1).Coprime (x.2+1)))
  have hb : 4*bad.card ≤ 3*n^2 := by exact_mod_cast (show (4:ℝ)*bad.card ≤ 3*(n:ℝ)^2 by linarith)
  omega

private theorem first_column (A : SL(2,ℤ)) (t : ℤ) (i : Fin 2) :
    (A*T^(t:ℤ)) i 0 = A i 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]

/-- Counting actual integral unimodular matrices modulo n, without a
surjectivity assumption on the reduction homomorphism. -/
theorem principal_index_cubic (n : ℕ) (hn : 0 < n) :
    n^3 ≤ 4*(Gamma n).index := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  let S := primitiveColumns n
  have col (c : S) : ∃ A : SL(2,ℤ), A 0 0 = (c.val.1+1:ℕ) ∧ A 1 0 = (c.val.2+1:ℕ) :=
    (Nat.isCoprime_iff_coprime.mpr (mem_filter.mp c.property).2).exists_SL2_col 0
  choose A top bot using col
  let ρ : SL(2,ℤ) →* SL(2,ZMod n) := Matrix.SpecialLinearGroup.map (Int.castRingHom _)
  let f (x : S × Fin n) : ρ.range :=
    ⟨ρ (A x.1 * T^(x.2:ℤ)),_,rfl⟩
  have recover {a b : ℕ} (ha : a<n) (hb : b<n) (h : ((a+1:ℕ):ZMod n) = (b+1:ℕ)) : a=b := by
    have h' : (a:ZMod n) = b := by simpa using h
    simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h'
  have inject : Function.Injective f := by
    rintro ⟨c,s⟩ ⟨d,t⟩ eqn
    have h : ρ (A c*T^(s:ℤ)) = ρ (A d*T^(t:ℤ)) := congrArg Subtype.val eqn
    have coords (i : Fin 2) : ((A c i 0):ZMod n) = ((A d i 0):ZMod n) := by
      simpa only [ρ,SL_reduction_mod_hom_val,first_column] using
        congrArg (fun M : SL(2,ZMod n) ↦ M i 0) h
    have hb (k : S) := mem_product.mp (mem_filter.mp k.property).1
    have ce : c = d := by
      apply Subtype.ext
      apply Prod.ext
      · apply recover (mem_range.mp (hb c).1) (mem_range.mp (hb d).1)
        simpa only [top,Int.cast_natCast] using coords 0
      · apply recover (mem_range.mp (hb c).2) (mem_range.mp (hb d).2)
        simpa only [bot,Int.cast_natCast] using coords 1
    subst d
    simp only [map_mul,mul_left_cancel_iff] at h
    have entry (b : ℤ) : ρ (T^b) 0 1 = (b:ZMod n) := by
      change ((T^b) 0 1 : ZMod n) = _
      rw [ModularGroup.coe_T_zpow]
      rfl
    have hst : (s.val:ZMod n) = (t.val:ZMod n) := by
      simpa only [entry,Int.cast_natCast] using congrArg (fun M : SL(2,ZMod n) ↦ M 0 1) h
    congr 1
    exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt s.isLt,ZMod.val_natCast_of_lt t.isLt] using congrArg ZMod.val hst)
  have size : S.card*n ≤ (Gamma n).index := by
    change _ ≤ ρ.ker.index
    rw [Subgroup.index_ker]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using Nat.card_le_card_of_injective f inject
  calc
    n^3 = n^2*n := by ring
    _ ≤ 4*S.card*n := Nat.mul_le_mul_right n (primitive_columns_lower n)
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 size

end OggCES.CDT
