import Std

/-! Finite identities for the long-address construction.

The incidence description starts after changing to a basis containing the
active columns. The repeated-index entries of the tensor have already been
set to zero. No claim about exterior powers or probabilities is implicit.
-/

namespace QGT.Exterior

section Incidences

variable {I E : Type} (mem : E → I → Prop) (active : I → Prop)

/-- All vertices of this edge belong to the active basis. -/
def internal (e : E) : Prop := ∀ i, mem e i → active i

/-- A homogeneous tensor in incidence coordinates. -/
structure Entries where
  cell : ∀ e i, mem e i → Bool
  equal : ∀ e i j hi hj, cell e i hi = cell e j hj
  zero : ∀ e i hi, ¬ active i → cell e i hi = false

abbrev FreeBits := ∀ e, internal mem active e → Bool

variable {mem active}

/-- Every incident vertex stores the same bit. Noninternal edges carry zero. -/
noncomputable def fill (bits : FreeBits mem active) : Entries mem active := by
  classical
  refine ⟨fun e _ _ => if h : internal mem active e then bits e h else false, ?_, ?_⟩
  · intros; rfl
  · intro e i hi off
    have h : ¬ internal mem active e := fun all => off (all i hi)
    exact dite_eq_right h

def read (pick : ∀ e, { i // mem e i }) (a : Entries mem active) :
    FreeBits mem active := fun e _ => a.cell e (pick e).val (pick e).property

theorem readAt (bits : FreeBits mem active) (e : E)
    (ok : internal mem active e) (i : I) (hi : mem e i) :
    (fill bits).cell e i hi = bits e ok := by
  classical
  exact dite_eq_left ok

theorem readFill (pick : ∀ e, { i // mem e i }) (bits : FreeBits mem active) :
    read pick (fill bits) = bits := by
  funext e ok
  exact readAt bits e ok _ _

theorem fillRead (pick : ∀ e, { i // mem e i }) (a : Entries mem active) :
    fill (read pick a) = a := by
  classical
  have same : (fill (read pick a)).cell = a.cell := by
    funext e i hi
    by_cases ok : internal mem active e
    · rw [readAt _ _ ok]
      exact a.equal e _ i _ hi
    · have ex : ∃ j, mem e j ∧ ¬active j := by
        apply Classical.byContradiction
        intro no
        apply ok
        intro j hj
        exact Classical.byContradiction fun h => no ⟨j, hj, h⟩
      obtain ⟨j, hj, off⟩ := ex
      rw [a.equal e i j hi hj, a.zero e j hj off]
      exact dite_eq_right ok
  suffices ∀ b c : Entries mem active, b.cell = c.cell → b = c from this _ _ same
  intro b c eq
  cases b
  cases c
  cases eq
  rfl

end Incidences

/-- The scalar expansion after the two orthogonality identities
    for a square Hadamard matrix have been applied. Here a and b
    stand for the squared norms of x and z, and c for <Qx,z>. -/
theorem completeSquare (j a b c : Int) :
    (j+1)*(a + (b - 2*c + j*a)) =
      b + ((j+1)^2*a - 2*(j+1)*c + j*b) := by
  grind

theorem tripleShift (r a x y z : Int) :
    (r+2*a+x+y, x+z, y+z) =
      (r+(x+a)+(y+a), (x+a)+(z-a), (y+a)+(z-a)) := by
  simp only [Prod.mk.injEq]
  omega

theorem signedPool (total ones : Int) : (total - ones) - total = -ones := by
  omega

end QGT.Exterior

#print axioms QGT.Exterior.readAt
#print axioms QGT.Exterior.readFill
#print axioms QGT.Exterior.fillRead
#print axioms QGT.Exterior.completeSquare
#print axioms QGT.Exterior.tripleShift
#print axioms QGT.Exterior.signedPool
