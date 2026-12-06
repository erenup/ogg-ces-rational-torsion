import OggCES.GammaOneLabeledDivisorProjection

/-! # The nonrational orbit columns of the appendix at prime-square levels -/

noncomputable section
namespace OggCES.J1.Cuspidal

variable {p : ℕ}

/-- At level p² the Fricke orbit has the label 0/1 and the other
nonrational orbits have the labels x/p for 1 ≤ x < p/2. -/
def squareCuspLabel (hp : p.Prime) (big : 5 ≤ p) (i : Fin ((p+1)/2)) : ProperCuspLabel (p^2) :=
  if z : i.val = 0 then ⟨⟨1,one_dvd _,0,by decide,by decide⟩,by nlinarith⟩
  else ⟨⟨p,by simp [pow_two],i.val,by omega,(hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < i.val) (by omega : i.val < p))).symm⟩,by nlinarith⟩

@[simp] theorem squareCuspLabel_numerator (hp : p.Prime) (big : 5 ≤ p) (i : Fin ((p+1)/2)) :
    (squareCuspLabel hp big i).val.numerator = i.val := by
  by_cases z : i.val=0 <;> simp [squareCuspLabel,z]

@[simp] theorem squareCuspLabel_denominator (hp : p.Prime) (big : 5 ≤ p) (i : Fin ((p+1)/2)) :
    (squareCuspLabel hp big i).val.denominator = if i.val=0 then 1 else p := by
  by_cases z : i.val=0 <;> simp [squareCuspLabel,z]

private theorem label_ext {N : ℕ} {l k : SignedCuspLabel N} (d : l.denominator = k.denominator)
    (n : l.numerator = k.numerator) : l=k := by cases l; cases k; congr

theorem squareCuspLabel_bijective (hp : p.Prime) (big : 5 ≤ p) : Function.Bijective (squareCuspLabel hp big) := by
  constructor
  · intro i j eqn
    apply Fin.ext
    simpa only [squareCuspLabel_numerator] using congrArg (fun l : ProperCuspLabel (p^2) ↦ l.val.numerator) eqn
  · intro l
    have kind : l.val.denominator = 1 ∨ l.val.denominator = p := by
      obtain ⟨a,le,e⟩ := (Nat.dvd_prime_pow hp).mp l.val.dvd_level
      rcases (by omega : a=0 ∨ a=1 ∨ a=2) with rfl|rfl|rfl
      · exact Or.inl (by simpa using e)
      · exact Or.inr (by simpa using e)
      · exact (l.property e).elim
    have zero : l.val.numerator = 0 ↔ l.val.denominator = 1 := by
      constructor
      · intro z
        have c := l.val.coprime
        simpa [z] using c
      · intro d
        have := l.val.small
        omega
    let i : Fin ((p+1)/2) := ⟨l.val.numerator,by have := l.val.small; omega⟩
    refine ⟨i,Subtype.ext (label_ext ?_ (squareCuspLabel_numerator hp big i))⟩
    rw [squareCuspLabel_denominator]
    by_cases h : l.val.numerator = 0
    · exact (if_pos (show i.val=0 from h)).trans (zero.mp h).symm
    · exact (if_neg (show i.val≠0 from h)).trans (kind.resolve_left (fun d ↦ h (zero.mpr d))).symm

end OggCES.J1.Cuspidal

