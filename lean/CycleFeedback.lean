import Std

/- A cycle of length 2*w has edges 0,...,2*w-1 in cyclic order.
   The value z i is the number of marked sites with edge label i.
   Entries outside this range are irrelevant. -/
namespace QGT.CycleFeedback

def unitMargins (w : Nat) (z : Nat → Nat) : Prop :=
  (∀ i, i + 1 < 2*w → z i + z (i + 1) = 1) ∧ z (2*w-1) + z 0 = 1

def pattern (b i : Nat) : Nat :=
  if i % 2 = 0 then b else 1 - b

theorem patternFeasible (w b : Nat) (hw : 0 < w) (hb : b ≤ 1) :
    unitMargins w (pattern b) := by
  constructor
  · intro i _
    unfold pattern
    split <;> split <;> omega
  · unfold pattern
    split <;> split <;> omega

theorem alternating (w : Nat) (z : Nat → Nat) (hw : 0 < w)
    (h : unitMargins w z) :
    z 0 ≤ 1 ∧ ∀ i, i < 2*w → z i = pattern (z 0) i := by
  have hzero := h.1 0 (by omega)
  have hb : z 0 ≤ 1 := by omega
  refine ⟨hb, ?_⟩
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have he := h.1 i hi
    have hp := (patternFeasible w (z 0) hw hb).1 i hi
    have hprev := ih (by omega)
    change z (i+1) = pattern (z 0) (i+1)
    omega

/-- Sum occupancies on the first r edges of parity p. -/
def parityCount (z : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => parityCount z p r + z (2*r+p)

theorem parityCounts (w : Nat) (z : Nat → Nat) (hw : 0 < w)
    (h : unitMargins w z) :
    (parityCount z 0 w = w ∧ parityCount z 1 w = 0) ∨
    (parityCount z 0 w = 0 ∧ parityCount z 1 w = w) := by
  obtain ⟨hb, ha⟩ := alternating w z hw h
  have aux : ∀ r, r ≤ w →
      parityCount z 0 r = r * z 0 ∧ parityCount z 1 r = r * (1 - z 0) := by
    intro r
    induction r with
    | zero => intro _; simp [parityCount]
    | succ r ih =>
      intro hr
      obtain ⟨h₀, h₁⟩ := ih (by omega)
      have even : z (2*r + 0) = z 0 := by
        rw [ha _ (by omega)]
        unfold pattern
        split <;> omega
      have odd : z (2*r + 1) = 1 - z 0 := by
        rw [ha _ (by omega)]
        unfold pattern
        split <;> omega
      constructor
      · rw [parityCount, h₀, even, Nat.succ_mul]
      · rw [parityCount, h₁, odd, Nat.succ_mul]
  obtain ⟨he, ho⟩ := aux w (Nat.le_refl w)
  rcases (show z 0 = 0 ∨ z 0 = 1 by omega) with hz | hz
  · right
    simpa [hz] using And.intro he ho
  · left
    simpa [hz] using And.intro he ho

theorem squaredContrast (w : Nat) (z : Nat → Nat) (hw : 0 < w)
    (h : unitMargins w z) :
    ((parityCount z 0 w : Int) - (parityCount z 1 w : Int))^2 =
      (w : Int)^2 := by
  rcases parityCounts w z hw h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · simp [h₀, h₁]
  · simp [h₀, h₁, Int.pow_succ, Int.neg_mul_neg]

end QGT.CycleFeedback

#print axioms QGT.CycleFeedback.patternFeasible
#print axioms QGT.CycleFeedback.alternating
#print axioms QGT.CycleFeedback.parityCounts
#print axioms QGT.CycleFeedback.squaredContrast
