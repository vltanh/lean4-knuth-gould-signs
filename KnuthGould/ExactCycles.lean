module

public import KnuthGould.Shape

@[expose] public section

namespace KnuthGould

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem positivePair {m : Nat} {x : Nat → K} {a b : Nat}
    (hab : a < b) (hbm : b < m) (ha : 0 < x a) (hb : x b < 0) :
    PositiveSamples m 2 x := by
  let f := fun i : Nat => if i = 0 then a else b
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hh : i = 0 ∨ i = 1 := by omega
    rcases hh with rfl | rfl <;> simp [f, StrictAt, ha, hb] <;> omega
  · intro i hi
    have hh : i = 0 := by omega
    subst i
    simpa [f] using hab

/-- The maximal even alternating subsequence length of a mixed no-four row is two. -/
theorem exact_two_cyclic_changes {m : Nat} {x : Nat → K}
    (hn : ∃ i < m, x i < 0) (hp : ∃ j < m, 0 < x j)
    (h4 : ¬ AlternatingFour m x) :
    CyclicSamples m 1 x ∧ ∀ q : Nat, 2 ≤ q → ¬ CyclicSamples m q x := by
  constructor
  · obtain ⟨i,hi,hneg⟩ := hn
    obtain ⟨j,hj,hpos⟩ := hp
    obtain h | h | h := lt_trichotomy i j
    · exact Or.inr (positivePair h hj (neg_pos.mpr hneg) (neg_lt_zero.mpr hpos))
    · subst j; exact (lt_asymm hneg hpos).elim
    · exact Or.inl (positivePair h hi hpos hneg)
  · intro q hq h
    have firstFour {v : Nat → K} (h : PositiveSamples m (2*q) v) : PositiveFour m v := by
      obtain ⟨f,hs,ho⟩ := h
      refine ⟨f 0,f 1,f 2,f 3,ho 0 (by omega),ho 1 (by omega),ho 2 (by omega),
        (hs 3 (by omega)).1,?_,?_,?_,?_⟩
      · simpa [StrictAt] using (hs 0 (by omega)).2
      · simpa [StrictAt] using (hs 1 (by omega)).2
      · simpa [StrictAt] using (hs 2 (by omega)).2
      · simpa [StrictAt] using (hs 3 (by omega)).2
    exact h4 (h.imp firstFour firstFour)

end KnuthGould
