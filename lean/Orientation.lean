import Std

namespace QGT.Orientation

/-- Three physical nonnegative counts reveal the parity of the two main bits.
    Subtraction occurs only after observing the counts. -/
theorem parity (a b x y z : Nat) :
    (((a + b + x + y : Nat) : Int) - (x + z : Nat) - (y + z : Nat)) % 2 =
      ((a + b : Nat) : Int) % 2 := by
  omega

/-- For relative parity r, flipping the anchor changes the three counts
    as if the three nuisance sums had been translated by v, v, -v. -/
theorem translation (r x y z : Int) :
    let v := 1 - r
    (1 + (1 - r) + x + y, x + z, y + z) =
      (r + (x + v) + (y + v), (x + v) + (z - v), (y + v) + (z - v)) := by
  dsimp
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

/-- Each comparison with the recorded parity agrees with the anchor test. -/
theorem aligned (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    b = (a + b) % 2 ↔ a = 0 := by
  omega

def countSelected (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => (if b = (a + b) % 2 then 1 else 0) + countSelected a rest

/-- With a correct parity vector the whole primary group contributes
    either all its marks or none. The first term counts the anchor. -/
theorem allOrNone (a : Nat) (bits : List Nat) (ha : a ≤ 1)
    (hbits : ∀ b ∈ bits, b ≤ 1) :
    (if a = 0 then 1 else 0) + countSelected a bits =
      if a = 0 then bits.length + 1 else 0 := by
  induction bits with
  | nil => simp [countSelected]
  | cons b rest ih =>
    have hb : b ≤ 1 := hbits b (by simp)
    have hrest : ∀ x ∈ rest, x ≤ 1 := by
      intro x hx
      exact hbits x (by simp [hx])
    specialize ih hrest
    simp only [countSelected, List.length_cons, aligned a b ha hb]
    by_cases hz : a = 0
    · simp only [ite_eq_left hz] at ih ⊢
      omega
    · simp only [ite_eq_right hz] at ih ⊢
      omega

/-- Number of retained disagreements used in the third-batch variance bound. -/
theorem manyDisagreements (total kept agree disagree : Nat)
    (hkeep : 10 * kept ≥ 9 * total)
    (hpartition : agree + disagree = kept)
    (halign : 2 * agree ≤ 2 * disagree + total) :
    5 * disagree ≥ total := by
  omega

/-- A dummy completion of a typical inner weight stays in range. -/
theorem dummyRange (base h weight : Nat)
    (hlo : base ≤ weight + h) (hhi : weight ≤ base + h) :
    base + h - weight ≤ 4*h ∧ weight + (base + h - weight) = base + h := by
  omega

end QGT.Orientation

#print axioms QGT.Orientation.parity
#print axioms QGT.Orientation.translation
#print axioms QGT.Orientation.aligned
#print axioms QGT.Orientation.allOrNone
#print axioms QGT.Orientation.manyDisagreements
#print axioms QGT.Orientation.dummyRange
