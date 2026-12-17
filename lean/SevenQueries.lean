import Std
/- Seven items, two marks, three tests, two guesses.
   A column is the ternary code a+3*b+9*c of its three binary entries.
   Pair addition has no carries. Repeated columns represent distinct items. -/
namespace Seven
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def alphabet : List Nat := [0,1,3,4,9,10,12,13]
def sums : List Nat → List Nat
  | [] => []
  | x::xs => xs.map (x+·) ++ sums xs

theorem sums_perm {xs ys : List Nat} (h : xs.Perm ys) : (sums xs).Perm (sums ys) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x h ih =>
    rw [sums,sums]
    exact (h.map _).append ih
  | swap x y l =>
    simp only [sums,List.map_cons,List.cons_append,← List.append_assoc,Nat.add_comm x y]
    exact List.Perm.cons _ (List.perm_append_comm.append_right _)
  | trans _ _ h1 h2 => exact h1.trans h2

def crowded (a : List Nat) : Bool := a.any fun x => decide (3 ≤ a.count x)
def check : Nat → Nat → List Nat → Bool
  | 0, _, acc => crowded (sums acc)
  | k+1, b, acc => alphabet.all fun x => decide (x < b) || check k x (x::acc)

theorem sound {k b : Nat} {acc xs : List Nat} (hc : check k b acc = true)
    (hl : xs.length = k) (hs : xs.Pairwise (· ≤ ·))
    (hv : ∀ x ∈ xs, x ∈ alphabet) (hb : ∀ x ∈ xs, b ≤ x) :
    ∃ t, 3 ≤ (sums (xs.reverse ++ acc)).count t := by
  induction xs generalizing k b acc with
  | nil =>
    simp at hl
    subst k
    obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hc
    exact ⟨t,of_decide_eq_true ht⟩
  | cons x xs ih =>
    subst k
    rw [List.length_cons,check] at hc
    have h := List.all_eq_true.mp hc x (hv x (by simp))
    have he := hb x (by simp)
    simp only [decide_eq_false (Nat.not_lt.mpr he),Bool.false_or] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih h rfl (List.pairwise_cons.mp hs).2
      (fun a ha => hv _ (by simp [ha])) (List.pairwise_cons.mp hs).1

theorem certificate : check 7 0 [] = true := by decide +kernel

theorem obstruction (xs : List Nat) (hl : xs.length = 7)
    (hv : ∀ x ∈ xs, x ∈ alphabet) : ∃ t, 3 ≤ (sums xs).count t := by
  let r := fun x y : Nat => decide (x ≤ y)
  let ys := xs.mergeSort r
  have p : ys.Perm xs := List.mergeSort_perm _ _
  have hs : ys.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := r)
      (by simp [r]; omega) (by simp [r]; omega) xs
    simpa [r,ys] using h
  obtain ⟨t,h⟩ := sound (xs := ys) certificate (p.length_eq.trans hl) hs
    (fun _ ha => hv _ (p.mem_iff.mp ha)) (fun _ _ => Nat.zero_le _)
  rw [List.append_nil,(sums_perm ((List.reverse_perm ys).trans p)).count_eq] at h
  exact ⟨t,h⟩

/-- In each equal-answer group, the last two supports are retained. -/
def missed : List Nat → Nat
  | [] => 0
  | a::as => missed as + if 2 ≤ as.count a then 1 else 0

theorem lost {t : Nat} {a : List Nat} (h : 3 ≤ a.count t) : 1 ≤ missed a := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.count_cons] at h
    rw [missed]
    by_cases e : x = t
    · subst x
      simp at h
      rw [ite_eq_left (by omega : 2 ≤ xs.count t)]
      omega
    · simp [e] at h
      exact Nat.le_trans (ih h) (Nat.le_add_right _ _)

def fixed (xs : List Nat) : Nat := 21 - missed (sums xs)
theorem fixedOpt :
    (∀ xs : List Nat, xs.length = 7 → (∀ x ∈ xs, x ∈ alphabet) → fixed xs ≤ 20) ∧
    ∃ xs : List Nat, xs.length = 7 ∧ (∀ x ∈ xs, x ∈ alphabet) ∧ fixed xs = 20 := by
  constructor
  · intro xs hl hv
    obtain ⟨t,h⟩ := obstruction xs hl hv
    unfold fixed
    have := lost h
    omega
  · refine ⟨[0,1,3,4,9,10,12],rfl,?_,by decide +kernel⟩
    simp [alphabet]

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x::xs => xs.map (x,·) ++ pairs xs
def test (s : List Nat) (p : Nat × Nat) :=
  (if p.1 ∈ s then 1 else 0) + (if p.2 ∈ s then 1 else 0)

def second (a : Nat) : List Nat :=
  if a = 0 then [4] else if a = 1 then [1,4,5] else [1]
def last (a b : Nat) : List Nat :=
  if a = 0 then [5] else if a = 1 then
    (if b = 0 then [2] else if b = 1 then [2,3,4] else []) else []

def adaptive (p : Nat × Nat) :=
  let a := test [1,2,3] p
  let b := test (second a) p
  a + 3*b + 9*test (last a b) p

theorem adaptiveOpt :
    let pop := pairs [1,2,3,4,5,6,7]
    pop.length = 21 ∧ pop.Nodup ∧
      (∀ p ∈ pop, ((pop.map adaptive).count (adaptive p)) ≤ 2) ∧
      21 - missed (pop.map adaptive) = 21 := by
  decide +kernel

#print axioms obstruction
#print axioms fixedOpt
#print axioms adaptiveOpt
end Seven

namespace Seven
set_option maxHeartbeats 4000000
abbrev Pair := Nat × Nat
abbrev Transcript := Nat × Nat × Nat
def items := [1,2,3,4,5,6,7]
def pop := pairs items
structure Policy where
  first : List Nat
  second : Nat → List Nat
  third : Nat → Nat → List Nat
def run (A : Policy) (p : Pair) : Transcript :=
  let a := test A.first p
  let b := test (A.second a) p
  (a,b,test (A.third a b) p)
def fixedPlan (S T U : List Nat) : Policy := ⟨S,fun _ => T,fun _ _ => U⟩
def pack (t : Transcript) := t.1 + 3*t.2.1 + 9*t.2.2
def col (S T U : List Nat) (i : Nat) :=
  (if i ∈ S then 1 else 0) + 3*(if i ∈ T then 1 else 0) + 9*(if i ∈ U then 1 else 0)
theorem binary (S T U : List Nat) (i : Nat) : col S T U i ∈ alphabet := by
  unfold col
  split <;> split <;> split <;> decide
theorem packed (S T U : List Nat) (p : Pair) :
    pack (run (fixedPlan S T U) p) = col S T U p.1 + col S T U p.2 := by
  simp only [pack,run,fixedPlan,test,col]
  simp only [Nat.mul_add]
  ac_rfl
theorem noCarry (A B : Policy) (x y : Pair) :
    pack (run A x) = pack (run B y) ↔ run A x = run B y := by
  have h (S : List Nat) (p : Pair) : test S p ≤ 2 := by unfold test;split <;> split <;> decide
  have u (P : Policy) (p : Pair) :
      (run P p).1 ≤ 2 ∧ (run P p).2.1 ≤ 2 ∧ (run P p).2.2 ≤ 2 := ⟨h _ _,h _ _,h _ _⟩
  constructor
  · have i := u A x
    have j := u B y
    unfold pack
    intro e
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · exact congrArg pack
theorem codes (S T U xs : List Nat) :
    sums (xs.map (col S T U)) =
      (pairs xs).map (fun p => pack (run (fixedPlan S T U) p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,sums,pairs,List.map_append,List.map_map,ih,Function.comp_def,packed]
def legal (D : Transcript → List Pair) :=
  ∀ t, (D t).length ≤ 2 ∧ (D t).Nodup ∧ D t ⊆ pop
def wins (A : Policy) (D : Transcript → List Pair) :=
  (pop.filter (fun p => decide (p ∈ D (run A p)))).length
theorem atMostTwo {l d : List Pair} (hn : l.Nodup) (hs : l ⊆ d) (hd : d.length ≤ 2) :
    l.length ≤ 2 := by
  match l with
  | [] | [_] | [_,_] => simp
  | x::y::z::xs =>
    have hx := hs (show x ∈ x::y::z::xs by simp)
    have hy := hs (show y ∈ x::y::z::xs by simp)
    have hz := hs (show z ∈ x::y::z::xs by simp)
    simp at hn
    match d with
    | [] => simp at hx
    | [_] => simp at hx hy; grind
    | [_,_] => simp at hx hy hz; grind
    | _::_::_::_ => simp at hd

theorem allFixed (S T U : List Nat) (D : Transcript → List Pair) (hd : legal D) :
    wins (fixedPlan S T U) D ≤ 20 := by
  let A := fixedPlan S T U
  have hp : pop.length = 21 ∧ pop.Nodup := by decide +kernel
  apply Classical.byContradiction
  intro bad
  have he : ∀ p ∈ pop, p ∈ D (run A p) := by
    have e := List.filter_sublist (l := pop) (p := fun p => decide (p ∈ D (run A p)))
    have h := List.filter_eq_self.mp (e.eq_of_length_le (by
      change pop.length ≤ wins (fixedPlan S T U) D; omega))
    exact fun p h' => of_decide_eq_true (h p h')
  have hcol (x) (hx : x ∈ items.map (col S T U)) : x ∈ alphabet := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact binary S T U i
  obtain ⟨t,ht⟩ := obstruction _ (by rw [List.length_map];rfl) hcol
  rw [codes,List.count_eq_length_filter,List.filter_map,List.length_map] at ht
  let L := pop.filter (fun p => pack (run A p) == t)
  change 3 ≤ L.length at ht
  have nd : L.Nodup := List.filter_sublist.nodup hp.2
  obtain ⟨p,hp'⟩ := List.exists_mem_of_ne_nil L (show L ≠ [] by intro e;rw [e] at ht;contradiction)
  have hs : L ⊆ D (run A p) := by
    intro x hx
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hx
    have h3 := (List.mem_filter.mp hp').2
    have eq : run A x = run A p := (noCarry A A x p).mp
      ((eq_of_beq h2).trans (eq_of_beq h3).symm)
    rw [← eq]; exact he x h1
  have := atMostTwo nd hs (hd _).1
  omega
def decode (A : Policy) (t : Transcript) :=
  (pop.filter fun p => decide (run A p = t)).take 2
theorem decoderLegal (A : Policy) : legal (decode A) := by
  intro t
  have sub : (decode A t).Sublist pop := (List.take_sublist _ _).trans List.filter_sublist
  exact ⟨List.length_take_le _ _,sub.nodup (by decide +kernel : pop.Nodup),sub.subset⟩
def adaptivePolicy : Policy := ⟨[1,2,3],second,last⟩
theorem actualOptima :
    (∀ S T U D, legal D → wins (fixedPlan S T U) D ≤ 20) ∧
    (∃ S T U D, legal D ∧ wins (fixedPlan S T U) D = 20) ∧
    (∀ A D, wins A D ≤ 21) ∧
    (∃ A D, legal D ∧ wins A D = 21) := by
  refine ⟨allFixed,⟨[2,4,6],[3,4,7],[5,6,7],_,decoderLegal (fixedPlan [2,4,6] [3,4,7] [5,6,7]),by decide +kernel⟩,?_,
    ⟨adaptivePolicy,_,decoderLegal adaptivePolicy,by decide +kernel⟩⟩
  intro A D
  unfold wins
  exact Nat.le_trans (List.length_filter_le _ pop) (by decide +kernel)
#print axioms noCarry
#print axioms actualOptima
theorem allPairs (i j : Nat) : (i,j) ∈ pop ↔ 1 ≤ i ∧ i < j ∧ j ≤ 7 := by
  have u : ∀ a b : Fin 8, (a.val,b.val) ∈ pop ↔ 1 ≤ a.val ∧ a.val < b.val ∧ b.val ≤ 7 := by
    decide +kernel
  have h : ∀ p ∈ pop, p.1 < 8 ∧ p.2 < 8 := by decide +kernel
  constructor
  · intro e
    have z := h _ e
    exact (u ⟨i,z.1⟩ ⟨j,z.2⟩).mp e
  · intro e
    exact (u ⟨i,by omega⟩ ⟨j,by omega⟩).mpr e
theorem queryCount (S : List Nat) (i j : Nat) :
    test S (i,j) = ([i,j].filter (fun x => decide (x ∈ S))).length := by
  by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [test,a,b]
theorem adaptiveEncoding (p : Pair) :
    pack (run adaptivePolicy p) = adaptive p := rfl
#print axioms allPairs
#print axioms queryCount
#print axioms adaptiveEncoding
end Seven
