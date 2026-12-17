import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/- Uniform-average success exponent for adaptive quantitative group testing.
   Single-file proof for Mathlib 4.36. The discrete converse comes first.
   Its analytic consequence is QGT.Rate.adaptiveStrongConverse.
   The matching fixed design and limits are QGT.Design.sharpExponent
   and QGT.Design.reliable. See the companion proof guide. -/

/-! A discrete feedback converse. All variables in the estimates are natural
numbers. No logarithms, probability axioms, or unproved analytic estimates. -/
set_option maxHeartbeats 1200000
namespace QGT

/-- An integer multiple of (1 + 1/A)^i on the working interval [0,M]. -/
def w (A M i : Nat) := (A+1)^i * A^(M-i)

variable {A M i j d s : Nat}

theorem wpos (a : 0 < A) (M i : Nat) : 0 < w A M i :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos a)

theorem step (h : i < M) : A * w A M (i+1) = A * w A M i + w A M i := by
  unfold w
  have e : A^(M-i) = A^(M-(i+1)) * A := by
    conv => lhs; arg 2; rw [show M-i = M-(i+1)+1 by omega]
    rw [Nat.pow_succ]
  rw [e, Nat.pow_succ]
  grind

theorem fromLE {p : Nat → Prop} {m n : Nat} (h : m ≤ n) (base : p m)
    (succ : ∀ j, m ≤ j → p j → p (j+1)) : p n := by
  obtain ⟨t,rfl⟩ := Nat.le.dest h
  clear h
  induction t with
  | zero => exact base
  | succ t ih => exact succ (m+t) (by omega) ih

theorem mono (a : 0 < A) (h : i ≤ j) (u : j ≤ M) : w A M i ≤ w A M j := by
  revert u
  apply fromLE (p := fun z => z ≤ M → w A M i ≤ w A M z) h
  · intro; exact Nat.le_refl _
  · intro j _ ih u
    apply Nat.le_trans (ih (by omega))
    apply Nat.le_of_mul_le_mul_left _ a
    rw [step (by omega : j < M)]
    omega

theorem tangent (a : 0 < A) (hi : i ≤ M) (hj : j ≤ M) :
    A * w A M j + i * w A M j ≤ A * w A M i + j * w A M j := by
  rcases Nat.le_total j i with h|h
  · revert hi
    apply fromLE (p := fun z => z ≤ M → A*w A M j + z*w A M j ≤ A*w A M z + j*w A M j) h
    · intro; exact Nat.le_refl _
    · intro i h ih hi
      have h1 := ih (by omega)
      have h2 := mono a h (by omega : i ≤ M)
      rw [Nat.succ_mul, step (by omega : i < M)]
      omega
  · have aux : ∀ t ≤ j, A * w A M t ≤ A * w A M i + (t-i) * w A M j ∨ t < i := by
      intro t ht
      induction t with
      | zero =>
        cases i with
        | zero => simp
        | succ i => exact .inr (by omega)
      | succ t ih =>
        by_cases hti : t < i
        · by_cases eq : t+1 = i
          · rw [eq]; simp
          · exact .inr (by omega)
        have h1 := (ih (by omega)).resolve_right hti
        have h2 := mono a (show t ≤ j by omega) hj
        left
        rw [step (by omega : t < M), show t+1-i=t-i+1 by omega, Nat.succ_mul]
        omega
    have h1 := (aux j (Nat.le_refl _)).resolve_right (by omega)
    have h2 := Nat.add_mul (j-i) i (w A M j)
    rw [Nat.sub_add_cancel h] at h2
    omega

theorem localGrowth (a : 0 < A) (hi : i+d ≤ M) (hd : 2*d ≤ A)
    (hs : 2*(d*d) ≤ A*s) :
    A*w A M (i+d) ≤ A*w A M i + (d+s)*w A M i := by
  have h := tangent a (show i ≤ M by omega) hi
  rw [Nat.add_mul] at h
  have ht : A*w A M (i+d) ≤ A*w A M i + d*w A M (i+d) := by omega
  have hl := Nat.mul_le_mul_right (w A M (i+d)) hd
  rw [Nat.mul_assoc] at hl
  have hh : A*w A M (i+d) ≤ A*(2*w A M i) := by
    rw [Nat.mul_left_comm]; omega
  have hm := Nat.le_of_mul_le_mul_left hh a
  have hu := Nat.mul_le_mul_left d ht
  rw [Nat.mul_left_comm d A, Nat.mul_add, Nat.mul_left_comm d A,
      ← Nat.mul_assoc d d] at hu
  have hv := Nat.mul_le_mul_left (d*d) hm
  rw [Nat.mul_left_comm (d*d) 2, ← Nat.mul_assoc] at hv
  have hw := Nat.mul_le_mul_right (w A M i) hs
  rw [Nat.mul_assoc A] at hw
  have hx : A*(d*w A M (i+d)) ≤ A*((d+s)*w A M i) := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  have hy := Nat.le_of_mul_le_mul_left hx a
  omega

theorem doubleWeight (a : 0 < A) (h : i+A*d ≤ M) :
    2^d*w A M i ≤ w A M (i+A*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at h ⊢
    have h1 := ih (by omega)
    have h2 := tangent a h (show i+A*d ≤ M by omega)
    rw [Nat.add_mul] at h2
    rw [Nat.pow_succ, Nat.mul_right_comm]
    apply Nat.le_of_mul_le_mul_left _ a
    have h3 := Nat.mul_le_mul_left A h1
    rw [← Nat.mul_assoc, Nat.mul_two]
    omega

abbrev Vec := Nat → Nat
def dot : Nat → Vec → Vec → Nat
  | 0, _, _ => 0
  | n+1, x, f => dot n x f + x n * f n

def one : Vec := fun _ => 1
def bits (x : Nat → Bool) : Vec := fun i => if x i then 1 else 0

variable {n k p y : Nat} {x f g r : Vec}

theorem dotLE (n : Nat) (x : Vec) (h : ∀ i, f i ≤ g i) : dot n x f ≤ dot n x g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h n))

theorem dotSwap (n : Nat) (x f : Vec) : dot n x f = dot n f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, dot, ih, Nat.mul_comm (x n)]

theorem dotAdd (n : Nat) (x f g : Vec) :
    dot n x (fun i => f i + g i) = dot n x f + dot n x g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, ih, dot, dot, Nat.mul_add]; omega

theorem dotMul (n : Nat) (x f : Vec) (t : Nat) :
    dot n x (fun i => t * f i) = t * dot n x f := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot, ih, dot, Nat.mul_add, Nat.mul_left_comm (x n)]

theorem dotConst (n : Nat) (x : Vec) (t : Nat) :
    dot n x (fun _ => t) = t * dot n x one := by
  simpa [one] using dotMul n x one t

theorem size (n : Nat) : dot n one one = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, ih]; simp [one]

def predict (n k : Nat) (f r : Vec) := k * dot n f r / dot n f one
def gap (p y : Nat) := y-p + (p-y)
def gain (k p y : Nat) (r : Vec) : Vec :=
  if p ≤ y then fun i => k-p + k*r i else fun i => p + k*(1-r i)

theorem gainBound (hp : p ≤ k) (hr : ∀ i, r i ≤ 1) (i : Nat) :
    gain k p y r i ≤ 2*k := by
  have h := Nat.mul_le_mul_left k (hr i)
  have h' := Nat.mul_le_mul_left k (show 1-r i ≤ 1 by omega)
  unfold gain
  split <;> dsimp <;> omega

theorem complement (hr : ∀ i, r i ≤ 1) (n : Nat) (x : Vec) :
    dot n x (fun i => 1-r i) + dot n x r = dot n x one := by
  rw [← dotAdd]
  have e : (fun i => 1-r i + r i) = one := by
    funext i; exact Nat.sub_add_cancel (hr i)
  rw [e]

theorem trueGain (hp : p ≤ k) (hr : ∀ i, r i ≤ 1)
    (hk : dot n x one = k) (hy : dot n x r = y) :
    dot n x (gain k p y r) = k*(k+gap p y) := by
  unfold gain gap
  split
  · rw [dotAdd, dotConst, dotMul, hk, hy, Nat.mul_comm (k-p), ← Nat.mul_add]
    congr 1; omega
  · have h := complement hr n x
    rw [hk, hy] at h
    rw [dotAdd, dotConst, dotMul, hk, Nat.mul_comm p, ← Nat.mul_add]
    congr 1; omega

theorem prediction (hw : 0 < dot n f one) (hr : ∀ i, r i ≤ 1)
    (y : Nat) (k : Nat) :
    predict n k f r ≤ k ∧
    dot n f (gain k (predict n k f r) y r) ≤ (k+1)*dot n f one := by
  let P := predict n k f r
  have lo : P * dot n f one ≤ k * dot n f r := Nat.div_mul_le_self _ _
  have up : k * dot n f r ≤ (P+1)*dot n f one := by
    have h := Nat.mod_lt (k * dot n f r) hw
    have h' := Nat.div_add_mod (k * dot n f r) (dot n f one)
    rw [Nat.succ_mul, Nat.mul_comm P]
    unfold P predict; omega
  have hp : P ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ hw
    exact Nat.le_trans lo (Nat.mul_le_mul_left k (dotLE n f hr))
  refine ⟨hp, ?_⟩
  change dot n f (gain k P y r) ≤ _
  unfold gain
  split
  · rw [dotAdd, dotConst, dotMul, Nat.succ_mul, Nat.sub_mul]
    rw [Nat.succ_mul] at up
    have h := Nat.mul_le_mul_right (dot n f one) hp
    omega
  · rw [dotAdd, dotConst, dotMul, Nat.succ_mul]
    have h := congrArg (k * ·) (complement hr n f)
    simp only [Nat.mul_add] at h
    omega

def weights (A M : Nat) (f : Vec) : Vec := fun i => w A M (f i)
def mass (n A M : Nat) (f : Vec) := dot n one (weights A M f)

theorem massPos (a : 0 < A) (hn : 0 < n) :
    0 < dot n (weights A M f) one := by
  cases n with
  | zero => omega
  | succ n =>
    rw [dot]
    have h : 0 < weights A M f n := wpos a _ _
    unfold one
    rw [Nat.mul_one]; omega

theorem weightedStep (a : 0 < A) (e : 8*(k*k) ≤ A*s)
    (hd : 4*k ≤ A) (hg : ∀ i, g i ≤ 2*k)
    (cap : ∀ i, f i + g i ≤ M)
    (h : dot n (weights A M f) g ≤ (k+1) * dot n (weights A M f) one) :
    A*mass n A M (fun i => f i+g i) ≤ (A+(k+1+s))*mass n A M f := by
  let F := weights A M f
  have u : ∀ i, A*weights A M (fun j => f j+g j) i ≤
      A*F i + (g i * F i + s * F i) := by
    intro i
    rw [← Nat.add_mul]
    have h1 := hg i
    have h2 := Nat.mul_le_mul h1 h1
    rw [Nat.mul_mul_mul_comm 2 k 2 k, show (2:Nat)*2 = 4 by rfl] at h2
    exact localGrowth a (cap i) (by omega) (by omega)
  have t := dotLE n one u
  rw [dotMul, dotAdd, dotMul, dotAdd, dotMul] at t
  have prod : dot n one (fun i => g i*F i) = dot n F g := by
    rw [dotSwap n F g]
    clear t h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [dot, dot, ih]
      simp [one]
  rw [prod] at t
  rw [dotSwap n (weights A M f) one] at h
  unfold mass
  rw [Nat.add_mul, Nat.add_mul (k+1)]
  exact Nat.le_trans t (Nat.add_le_add_left (Nat.add_le_add_right h _) _)

theorem nextBound (a : 0 < A) (b : Nat)
    (h : mass n A M f ≤ n*w A M b) (u : b+(k+1+s) ≤ M)
    (t : A*mass n A M g ≤ (A+(k+1+s))*mass n A M f) :
    mass n A M g ≤ n*w A M (b+(k+1+s)) := by
  have h1 := tangent a u (show b ≤ M by omega)
  rw [Nat.add_mul] at h1
  have h2 : (A+(k+1+s))*w A M b ≤ A*w A M (b+(k+1+s)) := by
    rw [Nat.add_mul]; omega
  apply Nat.le_of_mul_le_mul_left _ a
  apply Nat.le_trans t
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_left_comm, Nat.mul_left_comm A n]
  exact Nat.mul_le_mul_left n h2

theorem finishScore {b h : Nat} (a : 0 < A)
    (hn : n ≤ k*2^h) (hu : b+A*h ≤ M) (cap : ∀ i, f i ≤ M)
    (hx : ∀ i, x i ≤ 1) (hk : dot n x one = k)
    (hm : mass n A M f ≤ n*w A M b) :
    dot n x f ≤ k*(b+A*h) := by
  let t := b+A*h
  let W := w A M t
  have h1 : dot n x (weights A M f) ≤ k*W := by
    rw [dotSwap]
    apply Nat.le_trans (dotLE n (weights A M f) hx)
    rw [dotSwap]
    apply Nat.le_trans hm
    apply Nat.le_trans (Nat.mul_le_mul_right _ hn)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (doubleWeight a hu)
  have h2 : ∀ i, A*W + W*f i ≤ A*weights A M f i + t*W := by
    intro i
    rw [Nat.mul_comm W (f i)]
    exact tangent a (cap i) hu
  have h3 := dotLE n x h2
  rw [dotAdd, dotConst, dotMul, dotAdd, dotMul, dotConst, hk] at h3
  have h4 := Nat.mul_le_mul_left A h1
  rw [Nat.mul_right_comm A W k, Nat.mul_assoc, Nat.mul_right_comm t W k,
      Nat.mul_comm t k, Nat.mul_comm (k*t)] at h3
  apply Nat.le_of_mul_le_mul_left _ (wpos a M t)
  change W*dot n x f ≤ W*(k*t)
  omega

/-- A unary prefix, least significant bit first. -/
def unary : Nat → Nat → Nat
  | 0, z => 2*z
  | u+1, z => 2*unary u z + 1

theorem unaryInj {u v z t : Nat} (h : unary u z = unary v t) : u=v ∧ z=t := by
  induction u generalizing v with
  | zero => cases v <;> rw [unary, unary] at h <;> omega
  | succ u ih =>
    cases v with
    | zero => rw [unary, unary] at h; omega
    | succ v =>
      rw [unary, unary] at h
      have := ih (v := v) (by omega)
      omega

theorem unaryBound {z B : Nat} (u : Nat) (h : z < B) :
    unary u z < 2^u * (2*B) := by
  induction u with
  | zero => rw [unary, Nat.pow_zero, Nat.one_mul]; omega
  | succ u ih =>
    rw [unary, Nat.pow_succ, Nat.mul_comm (2^u), Nat.mul_assoc]
    omega

def digit (s p y : Nat) := 2*(gap p y % s) + if p ≤ y then 1 else 0
def push (s p y z : Nat) := digit s p y + (2*s)*unary (gap p y / s) z

theorem digitBound (hs : 0 < s) (p y : Nat) : digit s p y < 2*s := by
  have h := Nat.mod_lt (gap p y) hs
  unfold digit; split <;> omega

theorem pushInj {v z t : Nat} (hs : 0 < s) (h : push s p y z = push s p v t) :
    y=v ∧ z=t := by
  have h1 := congrArg (fun a => a % (2*s)) h
  simp only [push, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digitBound hs p y),
    Nat.mod_eq_of_lt (digitBound hs p v)] at h1
  have h2 := congrArg (fun a => a / (2*s)) h
  simp only [push, Nat.add_mul_div_left _ _ (show 0 < 2*s by omega),
    Nat.div_eq_of_lt (digitBound hs p y), Nat.div_eq_of_lt (digitBound hs p v),
    Nat.zero_add] at h2
  obtain ⟨he,ht⟩ := unaryInj h2
  have hy := Nat.div_add_mod (gap p y) s
  rw [he] at hy
  have hv := Nat.div_add_mod (gap p v) s
  unfold digit at h1
  unfold gap at h1 hy hv
  split at h1 <;> split at h1 <;> omega

theorem pushBound {q b c z : Nat} (hs : 0 < s)
    (hc : gap p y + c ≤ s*b)
    (hz : ∀ t, c ≤ s*t → z < (4*s)^q * 2^t) :
    push s p y z < (4*s)^(q+1)*2^b := by
  let u := gap p y / s
  have hu : s*u ≤ gap p y := Nat.mul_div_le _ _
  have hub : u ≤ b := Nat.le_of_mul_le_mul_left (by omega) hs
  have hsub : c ≤ s*(b-u) := by rw [Nat.mul_sub]; omega
  have ht := unaryBound u (hz (b-u) hsub)
  have eq : 2^u * (2*((4*s)^q * 2^(b-u))) = 2*((4*s)^q * 2^b) := by
    rw [Nat.mul_left_comm, Nat.mul_left_comm (2^u), ← Nat.pow_add,
        Nat.add_sub_of_le hub]
  rw [eq] at ht
  have h1 := Nat.mul_le_mul_left (2*s) (show unary u z + 1 ≤ _ from ht)
  rw [Nat.mul_succ] at h1
  have h2 := digitBound hs p y
  have e : (4*s)^(q+1)*2^b = 2*s*(2*((4*s)^q*2^b)) := by
    rw [Nat.pow_succ]; grind
  rw [e]
  change digit s p y + 2*s*unary u z < _
  omega

/-- The query reads the earlier answers in reverse order. -/
abbrev Ask := List Nat → Nat → Bool
structure Play where
  cost : Nat
  code : Nat
  answers : List Nat

def play (n k A M s : Nat) (ask : Ask) (x : Vec) :
    Nat → List Nat → Vec → Play
  | 0, _, _ => ⟨0,0,[]⟩
  | q+1, past, score =>
    let row := bits (ask past)
    let a := dot n x row
    let b := predict n k (weights A M score) row
    let tail := play n k A M s ask x q (a::past) (fun i => score i + gain k b a row i)
    ⟨gap b a + tail.cost, push s b a tail.code, a :: tail.answers⟩

variable {ask : Ask} {past : List Nat} {q : Nat}

theorem codeBound (hs : 0 < s) (b : Nat)
    (hc : (play n k A M s ask x q past f).cost ≤ s*b) :
    (play n k A M s ask x q past f).code < (4*s)^q * 2^b := by
  induction q generalizing b past f with
  | zero => simp [play, Nat.pow_pos (show 0 < 2 by omega)]
  | succ q ih =>
    rw [play] at hc ⊢
    exact pushBound hs hc (fun t h => ih t h)

theorem sameAnswers {x' : Vec} (hs : 0 < s)
    (h : (play n k A M s ask x q past f).code =
      (play n k A M s ask x' q past f).code) :
    (play n k A M s ask x q past f).answers =
      (play n k A M s ask x' q past f).answers := by
  induction q generalizing past f with
  | zero => rfl
  | succ q ih =>
    simp only [play] at h ⊢
    obtain ⟨he,ht⟩ := pushInj hs h
    rw [he] at ht ⊢
    rw [ih ht]

theorem bitBound (row : Nat → Bool) (i : Nat) : bits row i ≤ 1 := by
  unfold bits; split <;> omega

/-- Running potential and true-score invariants, closed at the end of play. -/
theorem costBound {h t z : Nat} (a : 0 < A) (hk : 0 < k) (hn : 0 < n)
    (pop : n ≤ k*2^h) (hd : 4*k ≤ A) (e : 8*(k*k) ≤ A*s)
    (hx : ∀ i, x i ≤ 1) (cnt : dot n x one = k)
    (room : (t+q)*(2*k+1+s)+A*h ≤ M) (cap : ∀ i, f i ≤ t*(2*k))
    (hm : mass n A M f ≤ n*w A M (t*(k+1+s)))
    (score : dot n x f = k*(t*k+z)) :
    z + (play n k A M s ask x q past f).cost ≤ (t+q)*(1+s)+A*h := by
  induction q generalizing t z past f with
  | zero =>
    rw [Nat.add_zero] at room
    have h1 := Nat.mul_le_mul_left t (show k+1+s ≤ 2*k+1+s by omega)
    have h2 := Nat.mul_le_mul_left t (show 2*k ≤ 2*k+1+s by omega)
    have h3 := finishScore a pop (by omega : t*(k+1+s)+A*h ≤ M)
      (fun i => Nat.le_trans (cap i) (by omega)) hx cnt hm
    rw [score] at h3
    have h4 := Nat.le_of_mul_le_mul_left h3 hk
    rw [Nat.mul_add, Nat.mul_add] at h4
    simp only [play, Nat.add_zero]
    rw [Nat.mul_add]
    omega
  | succ q ih =>
    let r := bits (ask past)
    let y := dot n x r
    let p := predict n k (weights A M f) r
    let g := gain k p y r
    let F : Vec := fun i => f i + g i
    have hr : ∀ i, r i ≤ 1 := bitBound _
    obtain ⟨hp,hg⟩ := prediction (massPos (M:=M) (f:=f) a hn) hr y k
    have gb : ∀ i, g i ≤ 2*k := gainBound hp hr
    have cap' : ∀ i, F i ≤ (t+1)*(2*k) := by
      intro i
      rw [Nat.succ_mul]
      exact Nat.add_le_add (cap i) (gb i)
    have h1 := Nat.mul_le_mul_right (2*k+1+s) (show t+1 ≤ t+(q+1) by omega)
    have h2 := Nat.mul_le_mul_left (t+1) (show 2*k ≤ 2*k+1+s by omega)
    have h3 := Nat.mul_le_mul_left (t+1) (show k+1+s ≤ 2*k+1+s by omega)
    have h4 : ∀ i, f i + g i ≤ M := fun i => Nat.le_trans (cap' i) (by omega)
    have hm' : mass n A M F ≤ n*w A M ((t+1)*(k+1+s)) := by
      rw [Nat.succ_mul] at h3 ⊢
      exact nextBound a _ hm (by omega) (weightedStep a e hd gb h4 hg)
    have sc : dot n x F = k*((t+1)*k+(z+gap p y)) := by
      unfold F
      rw [dotAdd, score, show dot n x g = k*(k+gap p y) from trueGain hp hr cnt rfl,
        ← Nat.mul_add, Nat.succ_mul]
      congr 1; omega
    have room' : (t+1+q)*(2*k+1+s)+A*h ≤ M := by
      rw [show t+1+q = t+(q+1) by omega]; exact room
    have H := ih (past:=y::past) room' cap' hm' sc
    rw [show t+1+q = t+(q+1) by omega, Nat.add_assoc z] at H
    exact H

def transcript (n : Nat) (ask : Ask) (x : Vec) : Nat → List Nat → List Nat
  | 0, _ => []
  | q+1, past =>
    let y := dot n x (bits (ask past))
    y :: transcript n ask x q (y::past)

theorem reads :
    (play n k A M s ask x q past f).answers = transcript n ask x q past := by
  induction q generalizing past f with
  | zero => rfl
  | succ q ih => simp only [play, transcript, ih]

variable {X : Type}

theorem covered [DecidableEq X] {xs ys : List X} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    have hy := sub x (by simp)
    have ht : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have ne : z ≠ x := by intro he; rw [he] at hz; exact no hz
      exact (List.mem_erase_of_ne ne).mpr (sub z (by simp [hz]))
    have h := ih nd' ht
    rw [List.length_erase_of_mem hy] at h
    have hp : 0 < ys.length := by cases ys <;> simp_all
    rw [List.length_cons]; omega

theorem coverByKeys (key : X → Nat) (out : X → List X) (xs : List X) (L : Nat)
    (len : ∀ x, (out x).length ≤ L)
    (ok : ∀ x ∈ xs, x ∈ out x)
    (shared : ∀ x y, key x = key y → out x = out y) (B : Nat) :
    ∃ ys : List X, ys.length ≤ B*L ∧ ∀ x ∈ xs, key x < B → x ∈ ys := by
  induction B with
  | zero => exact ⟨[], by simp, fun _ _ h => by omega⟩
  | succ B ih =>
    obtain ⟨ys,hl,hy⟩ := ih
    rw [Nat.succ_mul]
    by_cases h : ∃ x, key x = B
    · obtain ⟨u,hu⟩ := h
      refine ⟨ys ++ out u, ?_, ?_⟩
      · rw [List.length_append]; exact Nat.add_le_add hl (len u)
      · intro x hx hb
        rw [List.mem_append]
        by_cases he : key x = B
        · right
          rw [← shared x u (he.trans hu.symm)]
          exact ok x hx
        · exact .inl (hy x hx (by omega))
    · refine ⟨ys, by omega, ?_⟩
      intro x hx hb
      have he : key x ≠ B := fun e => h ⟨x,e⟩
      exact hy x hx (by omega)

/-- A finite deterministic list converse. X labels inputs, and marked x i
indicates membership of item i in the support. Only i < n are queried.
xs is any duplicate-free list of successfully decoded inputs. -/
theorem feedbackConverse [DecidableEq X] (marked : X → Nat → Bool)
    (ask : Ask) (decode : List Nat → List X) (xs : List X)
    (n k q L h t s : Nat) (hn : 0 < n) (hk : 0 < k)
    (pop : n ≤ k*2^h) (ht : 0 < t) (hs : 0 < s)
    (scale : 2*k ≤ t*s) (budget : t*t*h ≤ q)
    (nd : xs.Nodup)
    (weight : ∀ x ∈ xs, dot n (bits (marked x)) one = k)
    (lists : ∀ ys, (decode ys).length ≤ L)
    (success : ∀ x ∈ xs, x ∈ decode (transcript n ask (bits (marked x)) q [])) :
    xs.length ≤ (64*s)^q * L := by
  let A := 4*k*t
  let M := q*(2*k+1+s)+A*h
  let init : Vec := fun _ => 0
  let key := fun x => (play n k A M s ask (bits (marked x)) q [] init).code
  let out := fun x => decode (transcript n ask (bits (marked x)) q [])
  have share : ∀ x y, key x = key y → out x = out y := by
    intro x y e
    unfold key at e
    have he := sameAnswers hs e
    rw [reads, reads] at he
    exact congrArg decode he
  obtain ⟨ys,hl,hy⟩ := coverByKeys key out xs L (fun _ => lists _) success share ((64*s)^q)
  apply Nat.le_trans _ hl
  apply covered nd
  intro x hx
  apply hy x hx
  have hd : 4*k ≤ A := by
    have u := Nat.mul_le_mul_left (4*k) (show 1 ≤ t from ht)
    rw [Nat.mul_one] at u
    unfold A; omega
  have a : 0 < A := by omega
  have e : 8*(k*k) ≤ A*s := by
    calc
      _ = 4*k*(2*k) := by grind
      _ ≤ 4*k*(t*s) := Nat.mul_le_mul_left _ scale
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have u : A*h ≤ 2*s*q := by
    calc
      _ = 2*(2*k)*(t*h) := by unfold A; grind
      _ ≤ 2*(t*s)*(t*h) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale)
      _ = 2*s*(t*t*h) := by grind
      _ ≤ _ := Nat.mul_le_mul_left _ budget
  have hm : mass n A M init ≤ n*w A M (0*(k+1+s)) := by
    unfold mass weights init
    rw [dotConst, size, Nat.zero_mul, Nat.mul_comm]
  have sc : dot n (bits (marked x)) init = k*(0*k+0) := by
    unfold init
    rw [dotConst]; simp
  have hc := costBound (ask:=ask) (past:=[]) (q:=q) a hk hn pop hd e
    (bitBound _) (weight x hx) (by simp [M] : (0+q)*(2*k+1+s)+A*h ≤ M)
    (fun _ => Nat.zero_le _) hm sc
  have hq := Nat.mul_le_mul_left q (show 1 ≤ s from hs)
  rw [Nat.mul_one] at hq
  rw [Nat.zero_add, Nat.zero_add, Nat.mul_add, Nat.mul_one] at hc
  have eq : (64*s)^q = (4*s)^q * 2^(4*q) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
    congr 1; change 64*s = 4*s*16; omega
  rw [eq]
  apply codeBound hs
  rw [Nat.mul_left_comm, Nat.mul_comm s q]
  rw [Nat.mul_assoc 2 s q, Nat.mul_comm s q] at u
  unfold init
  omega

/-- The actual success set under the supplied strategy, with arbitrary
input labels. The full k-layer is one possible population. -/
noncomputable def hits [DecidableEq X] (n q : Nat) (marked : X → Nat → Bool)
    (pop : List X) (ask : Ask) (decode : List Nat → List X) :=
  pop.filter (fun x => (decode (transcript n ask (bits (marked x)) q [])).contains x)

/-- Discrete exponent form. The theorem does not assume any energy or
separation bound. It applies to every adaptive strategy on the given layer. -/
theorem dyadic [DecidableEq X] (marked : X → Nat → Bool) (pop : List X)
    (ask : Ask) (decode : List Nat → List X) (n k q L h a b : Nat)
    (hn : 0 < n) (hk : 0 < k) (sizeBound : n ≤ k*2^h)
    (scale : k ≤ 2^(a+b)) (budget : 2^(a+a)*h ≤ q)
    (nd : pop.Nodup) (weight : ∀ x ∈ pop, dot n (bits (marked x)) one = k)
    (lists : ∀ ys, (decode ys).length ≤ L) :
    (hits n q marked pop ask decode).length ≤ 2^((b+7)*q)*L := by
  have h1 : 2*k ≤ 2^a * 2^(b+1) := by
    rw [← Nat.pow_add, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm 2 k]
    exact Nat.mul_le_mul_right _ scale
  rw [Nat.pow_add] at budget
  have eq : 2^((b+7)*q) = (64*2^(b+1))^q := by
    rw [Nat.pow_mul, show b+7 = 6+(b+1) by omega, Nat.pow_add]
  rw [eq]
  unfold hits
  apply feedbackConverse marked ask decode _ n k q L h (2^a) (2^(b+1)) hn hk sizeBound
    (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) h1 budget
    (List.Pairwise.filter _ nd) _ lists
  · intro x hx
    exact List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  · intro x hx
    exact weight x (List.mem_filter.mp hx).1

/-- Count successful (seed, input) pairs. Repetitions of a seed are allowed.
The inequality states that the average success probability is at most 2^(-D)
when the two nonempty lists carry the uniform distributions. -/
theorem strongConverse [DecidableEq X] {Seed : Type} (marked : X → Nat → Bool)
    (pop : List X) (seeds : List Seed) (ask : Seed → Ask)
    (decode : Seed → List Nat → List X) (n k q L h a b D : Nat)
    (hn : 0 < n) (hk : 0 < k) (sizeBound : n ≤ k*2^h)
    (scale : k ≤ 2^(a+b)) (budget : 2^(a+a)*h ≤ q)
    (nd : pop.Nodup) (weight : ∀ x ∈ pop, dot n (bits (marked x)) one = k)
    (lists : ∀ seed ys, (decode seed ys).length ≤ L)
    (deficit : 2^((b+7)*q+D)*L ≤ pop.length) :
    (seeds.map (fun r => (hits n q marked pop (ask r) (decode r)).length)).sum * 2^D
      ≤ seeds.length * pop.length := by
  induction seeds with
  | nil => simp
  | cons r rs ih =>
    have h1 := dyadic marked pop (ask r) (decode r) n k q L h a b hn hk
      sizeBound scale budget nd weight (lists r)
    have h2 := Nat.mul_le_mul_right (2^D) h1
    rw [Nat.mul_right_comm _ L, ← Nat.pow_add] at h2
    rw [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons, Nat.succ_mul,
      Nat.add_comm _ pop.length]
    exact Nat.add_le_add (Nat.le_trans h2 deficit) ih

/-- A finite form displaying the factor of two. Take ell and g to be
ceilings of log2(k) and log2(ell), and m a lower bound in bits on the input
population. J allows any fixed positive normalized test budget. -/
theorem factorTwo [DecidableEq X] {Seed : Type} (marked : X → Nat → Bool)
    (pop : List X) (seeds : List Seed) (ask : Seed → Ask)
    (decode : Seed → List Nat → List X) (n k q L h ell g J m l D : Nat)
    (hn : 0 < n) (hk : 0 < k) (sizeBound : n ≤ k*2^h)
    (klo : 2^(ell-1) ≤ k) (khi : k ≤ 2^ell) (gHi : ell ≤ 2^g)
    (large : g+J+2 ≤ ell)
    (entropy : k*h ≤ 2*m) (population : 2^m ≤ pop.length)
    (budget : m ≤ 2^J * ell * q)
    (nd : pop.Nodup) (weight : ∀ x ∈ pop, dot n (bits (marked x)) one = k)
    (lists : ∀ seed ys, (decode seed ys).length ≤ L) (listBits : L ≤ 2^l)
    (gapBits : (ell+g+J+17)*q + 2*(D+l) ≤ 2*m) :
    (seeds.map (fun r => (hits n q marked pop (ask r) (decode r)).length)).sum * 2^D
      ≤ seeds.length * pop.length := by
  let a := (ell-g-J-2)/2
  let b := ell-a
  have scale : k ≤ 2^(a+b) := by
    rw [show a+b = ell by unfold b a; omega]
    exact khi
  have e1 : a+a+1+J+g ≤ ell-1 := by unfold a; omega
  have e2 : 2*(b+7) ≤ ell+g+J+17 := by unfold b a; omega
  have h1 : 2^(a+a)*2*2^J*ell ≤ k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ gHi)
    apply Nat.le_trans _ klo
    rw [show 2^(a+a)*2 = 2^(a+a+1) by rw [Nat.pow_succ], ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) e1
  have h2 : 2^(a+a)*h ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(2^J*ell) from
      Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))
    calc
      _ = 2^(a+a)*2*2^J*ell*h := by grind
      _ ≤ k*h := Nat.mul_le_mul_right _ h1
      _ ≤ 2*m := entropy
      _ ≤ 2*(2^J*ell*q) := Nat.mul_le_mul_left _ budget
      _ = _ := (Nat.mul_assoc _ _ _).symm
  apply strongConverse marked pop seeds ask decode n k q L h a b D hn hk
    sizeBound scale h2 nd weight lists
  apply Nat.le_trans (Nat.mul_le_mul_left _ listBits)
  rw [← Nat.pow_add]
  apply Nat.le_trans _ population
  apply Nat.pow_le_pow_right (by omega)
  have h3 := Nat.mul_le_mul_right q e2
  rw [Nat.mul_assoc 2] at h3
  omega

end QGT

/- Exact integer and rational-cut formulation of the asymptotic converse.
   This block follows the checked finite proof in Feedback.lean. -/
namespace QGT.Rate
noncomputable section

abbrev Word := List Bool

def mark (x : Word) (i : Nat) := x[i]?.getD false

def layer : Nat → Nat → List Word
  | 0, 0 => [[]]
  | 0, _+1 => []
  | n+1, 0 => (layer n 0).map (false :: ·)
  | n+1, k+1 => (layer n (k+1)).map (false :: ·) ++ (layer n k).map (true :: ·)

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => binom n 0
  | n+1, k+1 => binom n (k+1) + binom n k

theorem layerSize (n k : Nat) : (layer n k).length = binom n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp only [layer, List.length_map, List.length_append, ih, binom]

theorem consND (b : Bool) {xs : List Word} (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨a,c⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih c⟩
    intro e
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp e
    have : z = x := (List.cons.inj ez).2
    exact a (this ▸ hz)

theorem layerND (n k : Nat) : (layer n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [layer]
  | succ n ih =>
    cases k with
    | zero => exact consND false (ih 0)
    | succ k =>
      rw [layer, List.nodup_append]
      refine ⟨consND _ (ih _), consND _ (ih _), ?_⟩
      intro x hx y hy e
      obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
      obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
      cases ((List.cons.inj (ha.trans (e.trans hb.symm))).1)

def wt (n : Nat) (x : Word) := dot n (bits (mark x)) one

theorem wtCons (n : Nat) (x : Word) (b : Bool) :
    wt (n+1) (b::x) = wt n x + (if b then 1 else 0) := by
  induction n with
  | zero => simp [wt, dot, bits, mark, one]
  | succ n ih =>
    have eq (r : Nat) (z : Word) : wt (r+1) z = wt r z + bits (mark z) r := by
      simp [wt, dot, one]
    rw [eq, ih, eq]
    have e : bits (mark (b::x)) (n+1) = bits (mark x) n := by
      unfold bits mark
      rw [List.getElem?_cons_succ]
    rw [e, Nat.add_right_comm]

theorem fullLayer (n k : Nat) (x : Word) :
    x ∈ layer n k ↔ x.length = n ∧ wt n x = k := by
  induction n generalizing k x with
  | zero =>
    cases x <;> cases k <;> simp [layer, wt, dot]
  | succ n ih =>
    cases x with
    | nil => cases k <;> simp [layer]
    | cons b x =>
      cases k <;> cases b <;> simp [layer, List.mem_map, ih, wtCons]

theorem layerWt (n k : Nat) : ∀ x ∈ layer n k, dot n (bits (mark x)) one = k :=
  fun x hx => ((fullLayer n k x).mp hx).2

theorem binomMono (k : Nat) {m n : Nat} (le : m ≤ n) : binom m k ≤ binom n k := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n _ ih => cases k <;> rw [binom] <;> omega

theorem block (n k d : Nat) : d * binom n k ≤ binom (n+d) (k+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, binom]
    exact Nat.add_le_add ih (binomMono k (Nat.le_add_right n d))

theorem lowerBinom (k d : Nat) : d^k ≤ binom (k*d) k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ d, Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left d ih) (block (k*d) k d)

theorem populationBound {n k : Nat} (hk : 0 < k) (hn : 2*k ≤ n) :
    ∃ h, n ≤ k*2^h ∧ 2^(k*(h-1)) ≤ binom n k ∧ 2 ≤ h := by
  let j := (n/k).log2
  have hd : 2 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  have hj : 1 ≤ j := (Nat.le_log2 (by omega : n/k ≠ 0)).mpr hd
  refine ⟨j+1, ?_, ?_, by omega⟩
  · have e : n/k < 2^(j+1) := Nat.lt_log2_self
    have := (Nat.div_lt_iff_lt_mul hk).mp e
    rw [Nat.mul_comm] at this
    exact Nat.le_of_lt this
  · rw [Nat.add_sub_cancel, Nat.mul_comm, Nat.pow_mul]
    have lo : 2^j ≤ n/k := Nat.log2_self_le (by omega)
    exact Nat.le_trans (lowerBinom k _) (binomMono k (Nat.le_trans
      (Nat.mul_le_mul_left k lo) (Nat.mul_div_le n k)))

/-- A deliberately loose cutoff. It is uniform in n, q, L. -/
def cutoff (T : Nat) := 2^((2*T)*(8*T*(T+1)+18))

theorem squarePow {g : Nat} (hg : 4 ≤ g) : g*g ≤ 2^g := by
  induction hg with
  | refl => decide
  | @step g h ih =>
    have inc : 2*g+1 ≤ 4*g := by
      have h0 : 4 ≤ g := h
      omega
    have hh := Nat.le_trans inc (Nat.mul_le_mul_right g h)
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

theorem scales {T k : Nat} (hT : 0 < T) (hk : cutoff T ≤ k) :
    ∃ a b, k ≤ 2^(a+b) ∧ 2^(2*T*(b+7)) ≤ k^(T+1) ∧
      2*T*(b+7)*2*2^(a+a) ≤ k := by
  have kp : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  let e := k.log2
  let g := e / (2*T)
  let a := (e-g)/2
  let b := e+1-a
  have ge : 8*T*(T+1)+18 ≤ g := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*T)).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_log2 (by omega : k ≠ 0)).mpr hk
  have l : 2*T*g ≤ e := Nat.mul_div_le _ _
  have lg : g ≤ e := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*T)) l
  have u : e < (g+1)*(2*T) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*T)).mp (Nat.lt_succ_self g)
  have l1 : 2*(b+7) ≤ e+g+17 := by unfold b a; omega
  have l2 : 2*T*(b+7) ≤ e*(T+1) := by
    have h17 := Nat.mul_le_mul_left T (show 17 ≤ g by omega)
    have h1 := Nat.mul_le_mul_left T l1
    rw [Nat.mul_add T (e+g) 17, Nat.mul_add T e g, Nat.mul_comm T e] at h1
    rw [Nat.mul_assoc] at l
    rw [Nat.mul_comm 2 T, Nat.mul_assoc, Nat.mul_succ e T]
    omega
  have l3 : e*(T+1)*2 ≤ 2^g := by
    have h1 := Nat.mul_le_mul_right (T+1) (Nat.le_of_lt u)
    have h2 := Nat.mul_le_mul_right (T+1) (Nat.mul_le_mul_right (2*T)
      (show g+1 ≤ 2*g by omega))
    have h3 := Nat.mul_le_mul_left g (show 8*T*(T+1) ≤ g by omega)
    have h4 : 2*g*(2*T)*(T+1)*2 = g*(8*T*(T+1)) := by
      rw [show 8 = 2*2*2 by decide]
      ac_rfl
    apply Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.le_trans h1 h2))
    rw [h4]
    exact Nat.le_trans h3 (squarePow (by omega : 4 ≤ g))
  have lo : 2^e ≤ k := Nat.log2_self_le (by omega)
  refine ⟨a,b, ?_, ?_, ?_⟩
  · rw [show a+b = e+1 by unfold b a; omega]
    exact Nat.le_of_lt Nat.lt_log2_self
  · have h := Nat.pow_le_pow_left lo (T+1)
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) l2) h
  · have h := Nat.le_trans (Nat.mul_le_mul_right 2 l2) l3
    apply Nat.le_trans (Nat.mul_le_mul_right (2^(a+a)) h)
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold a; omega : g+(a+a) ≤ e)) lo

/-- Padding costs no information. The decoder ignores every answer past q. -/
theorem transcriptPrefix (n q z : Nat) (ask : Ask) (x : Vec) (past : List Nat) :
    (transcript n ask x (q+z) past).take q = transcript n ask x q past := by
  induction q generalizing past with
  | zero => simp [transcript]
  | succ q ih => simp only [Nat.succ_add, transcript, List.take_succ_cons, ih]

structure Strategy (L : Nat) where
  ask : Ask
  out : List Nat → List Word
  bound : ∀ ys, (out ys).length ≤ L

def count (n k q : Nat) {L : Nat} (A : Strategy L) :=
  (hits n q mark (layer n k) A.ask A.out).length

theorem countLE (n k q : Nat) {L : Nat} (A : Strategy L) :
    count n k q A ≤ binom n k := by
  rw [← layerSize]
  exact List.length_filter_le _ _

theorem padded {n k h a b : Nat} (hn : 0 < n) (hk : 0 < k)
    (size : n ≤ k*2^h) (scale : k ≤ 2^(a+b))
    (q : Nat) {L : Nat} (A : Strategy L) :
    count n k q A ≤ 2^((b+7)*(q+2^(a+a)*h))*L := by
  let z := 2^(a+a)*h
  have e := dyadic mark (layer n k) A.ask (fun ys => A.out (ys.take q)) n k (q+z) L
    h a b hn hk size scale (Nat.le_add_left _ _) (layerND n k) (layerWt n k)
    (fun _ => A.bound _)
  unfold hits at e
  simp only [transcriptPrefix] at e
  exact e

theorem uniformCount {T n k : Nat} (hT : 0 < T)
    (hk : cutoff T ≤ k) (hn : 2*k ≤ n) (q : Nat) {L : Nat} (A : Strategy L) :
    count n k q A ^ (2*T) ≤ k^((T+1)*q)*binom n k*L^(2*T) := by
  have kp : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  obtain ⟨h,size,pop,hh⟩ := populationBound kp hn
  obtain ⟨a,b,scale,small,spare⟩ := scales hT hk
  have rem : 2*T*(b+7)*(2^(a+a)*h) ≤ k*(h-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = 2*T*(b+7)*2*2^(a+a)*h := by ac_rfl
      _ ≤ k*h := Nat.mul_le_mul_right h spare
      _ ≤ k*(2*(h-1)) := Nat.mul_le_mul_left k (by omega)
      _ = _ := by ac_rfl
  have u := Nat.pow_le_pow_left (padded (by omega) kp size scale q A) (2*T)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm _ (2*T), ← Nat.mul_assoc,
    Nat.mul_add, Nat.pow_add, Nat.pow_mul 2 (2*T*(b+7)) q] at u
  rw [Nat.pow_mul k]
  exact Nat.le_trans u (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left small q)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) rem) pop)))

/-- A strategy-independent maximum exists even though strategies are functions. -/
theorem maximizer (n k q L : Nat) :
    ∃ B : Strategy L, ∀ A : Strategy L, count n k q A ≤ count n k q B := by
  suffices aux : ∀ m : Nat, (∀ A : Strategy L, count n k q A ≤ m) →
      ∃ B : Strategy L, ∀ A : Strategy L, count n k q A ≤ count n k q B from
    aux _ (countLE n k q)
  intro m
  induction m with
  | zero =>
    intro h
    exact ⟨⟨fun _ _ => false,fun _ => [],fun _ => Nat.zero_le _⟩,
      fun A => Nat.le_trans (h A) (Nat.zero_le _)⟩
  | succ m ih =>
    intro h
    by_cases u : ∃ A : Strategy L, count n k q A = m+1
    · obtain ⟨A,ha⟩ := u
      exact ⟨A,fun B => Nat.le_trans (h B) (Nat.le_of_eq ha.symm)⟩
    · apply ih
      intro A
      have ne : count n k q A ≠ m+1 := fun e => u ⟨A,e⟩
      have := h A
      omega

def best (n k q L : Nat) := count n k q (Classical.choose (maximizer n k q L))

theorem leBest (n k q : Nat) {L : Nat} (A : Strategy L) :
    count n k q A ≤ best n k q L :=
  Classical.choose_spec (maximizer n k q L) A

theorem bestLE (n k q L : Nat) : best n k q L ≤ binom n k :=
  countLE _ _ _ _

theorem absorb {k q N L U t a b r : Nat}
    (ht : 0 < t) (hN : 0 < N)
    (tests : k^(q*t) ≤ N^a) (list : L^t ≤ N^b)
    (gap : a+2*b+2*r < 2*t)
    (cap : U^(2*(3*t)) ≤ k^((3*t+1)*q)*N*L^(2*(3*t))) :
    U^t*N^r ≤ N^t := by
  have one : k^q ≤ N^2 := by
    apply (Nat.pow_le_pow_iff_left (by omega : t ≠ 0)).mp
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.le_trans tests (Nat.pow_le_pow_right hN (by omega))
  have x : k^((3*t+1)*q) ≤ N^(a*3+2) := by
    rw [Nat.add_mul, Nat.one_mul, show 3*t*q = q*t*3 by ac_rfl, Nat.pow_add,
      Nat.pow_mul k (q*t) 3, Nat.pow_add N, Nat.pow_mul N]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left tests 3) one
  have y : L^(2*(3*t)) ≤ N^(b*6) := by
    rw [show 2*(3*t) = t*6 by omega, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left list 6
  have z := Nat.le_trans cap (Nat.mul_le_mul (Nat.mul_le_mul_right N x) y)
  rw [← Nat.pow_succ, ← Nat.pow_add, show 2*(3*t) = t*6 by omega, Nat.pow_mul U] at z
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul N r, ← Nat.pow_mul N t]
  apply Nat.le_trans (Nat.mul_le_mul_right _ z)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right hN (by omega)

/-- Uniform rational exponent bound. The threshold does not depend on q or L.
    In particular no lower bound on the normalized test budget is needed. -/
theorem rationalBound {n k q L t a b r : Nat} (ht : 0 < t)
    (hk : cutoff (3*t) ≤ k) (hn : 2*k ≤ n)
    (tests : k^(q*t) ≤ (binom n k)^a) (list : L^t ≤ (binom n k)^b)
    (gap : a+2*b+2*r < 2*t) :
    (best n k q L)^t * (binom n k)^r ≤ (binom n k)^t := by
  have kp : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hk
  obtain ⟨_,_,pop,_⟩ := populationBound kp hn
  exact absorb ht (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) pop) tests list gap
    (uniformCount (by omega) hk hn q (Classical.choose (maximizer n k q L)))

/-- An eventual assertion along an arbitrary sequence of instances. -/
def Eventually (p : Nat → Prop) := ∃ i, ∀ j, i ≤ j → p j

/-- A nonnegative real is used only through rational upper tests:
    C a m means c < a/m (m positive). The result is uniform in the
    predicates, so no completeness or regularity hypotheses are required. -/
abbrev Upper := Nat → Nat → Prop

structure Family where
  n : Nat → Nat
  k : Nat → Nat
  q : Nat → Nat
  L : Nat → Nat
  half : ∀ i, 2*k i ≤ n i
  positive : ∀ i, 0 < k i
  nonempty : ∀ i, 0 < L i
  grows : ∀ K, Eventually (fun i => K ≤ k i)

def N (F : Family) (i : Nat) := binom (F.n i) (F.k i)

def optimum (F : Family) (i : Nat) := best (F.n i) (F.k i) (F.q i) (F.L i)

theorem Nlarge (F : Family) (i : Nat) : 2 ≤ N F i := by
  obtain ⟨h,_,pop,hh⟩ := populationBound (F.positive i) (F.half i)
  exact Nat.le_trans (Nat.le_self_pow
    (Nat.ne_of_gt (Nat.mul_pos (F.positive i) (show 0 < h-1 by omega))) 2) pop

theorem hitFromMem {X : Type} [DecidableEq X] {x : X} (n q : Nat)
    (f : X → Nat → Bool) {xs : List X} (ask : Ask) (out : List Nat → List X)
    (hx : x ∈ xs) (hy : ∀ ys, x ∈ out ys) : x ∈ hits n q f xs ask out :=
  List.mem_filter.mpr ⟨hx, List.contains_iff_mem.mpr (hy _)⟩

theorem optimumPositive (F : Family) (i : Nat) : 0 < optimum F i := by
  have ne : 0 < (layer (F.n i) (F.k i)).length := by
    rw [layerSize]
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nlarge F i)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ne)
  let A : Strategy (F.L i) := ⟨fun _ _ => false, fun _ => [x], fun _ => F.nonempty i⟩
  apply Nat.lt_of_lt_of_le _ (leBest (F.n i) (F.k i) (F.q i) A)
  have mx : x ∈ hits (F.n i) (F.q i) mark (layer (F.n i) (F.k i)) A.ask A.out := by
    exact hitFromMem _ _ mark A.ask A.out hx (fun _ => by simp [A])
  exact List.length_pos_iff.mpr (fun h => by rw [h] at mx; cases mx)

/-- Only the upper halves of the two convergence hypotheses are used.
    k^(q*m) ≤ N^a encodes q log(k)/log(N) ≤ a/m, exactly. -/
def TestRate (F : Family) (C : Upper) :=
  ∀ a m, 0 < m → C a m → Eventually
    (fun i => (F.k i)^(F.q i*m) ≤ (N F i)^a)

def ListRate (F : Family) (V : Upper) :=
  ∀ b m, 0 < m → V b m → Eventually
    (fun i => (F.L i)^m ≤ (N F i)^b)

/-- Strict lower rational tests for max(1-c/2-v,0).
    With t positive the last inequality reads
    r/t + (a/m)/2 + b/m < 1. -/
def Gap (C V : Upper) (r t : Nat) :=
  ∃ m a b : Nat, 0 < m ∧ C a m ∧ V b m ∧
    a*t + 2*(b*t) + 2*(r*m) < 2*(m*t)

/-- The upper limit of log(num/den)/log(base) is at most the
    negative of the rate specified by G. The r=0 clause is the
    trivial upper bound zero. No convention about log(0) is needed. -/
def LogLimsupLE (base num den : Nat → Nat) (G : Upper) :=
  ∀ r t : Nat, 0 < t → (r = 0 ∨ G r t) →
    Eventually (fun i => (num i)^t*(base i)^r ≤ (den i)^t)

/-- The optimal adaptive strong converse in rational-cut form. -/
theorem adaptiveLimsup (F : Family) (C V : Upper)
    (tests : TestRate F C) (lists : ListRate F V) :
    LogLimsupLE (N F) (optimum F) (N F) (Gap C V) := by
  intro r t ht hr
  rcases hr with h0 | ⟨m,a,b,hm,hc,hv,hg⟩
  · refine ⟨0, fun i _ => ?_⟩
    change (optimum F i)^t * (N F i)^r ≤ (N F i)^t
    rw [h0, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_le_pow_left (bestLE _ _ _ _) _
  · obtain ⟨i,ik⟩ := F.grows (cutoff (3*(m*t)))
    obtain ⟨j,ij⟩ := tests a m hm hc
    obtain ⟨l,il⟩ := lists b m hm hv
    refine ⟨i+j+l, ?_⟩
    intro u hu
    have tq := Nat.pow_le_pow_left (ij u (by omega)) t
    have tl := Nat.pow_le_pow_left (il u (by omega)) t
    rw [← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_mul] at tq
    rw [← Nat.pow_mul, ← Nat.pow_mul] at tl
    have res := rationalBound (Nat.mul_pos hm ht) (ik u (by omega))
      (F.half u) tq tl hg
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hm)).mp
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm t m]
    exact res

/-- A finite distribution of private seeds may repeat strategies.
    All its average success counts are bounded by the same optimum. -/
def seedHits (F : Family) (i : Nat) (s : List (Strategy (F.L i))) :=
  (s.map (count (F.n i) (F.k i) (F.q i))).sum

theorem seedBound (F : Family) (i : Nat) (s : List (Strategy (F.L i))) :
    seedHits F i s ≤ s.length * optimum F i := by
  induction s with
  | nil => simp [seedHits]
  | cons A s ih =>
    unfold seedHits at *
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ (optimum F i)]
    exact Nat.add_le_add (leBest _ _ _ A) ih

theorem randomizedLimsup (F : Family) (C V : Upper)
    (tests : TestRate F C) (lists : ListRate F V)
    (s : ∀ i, List (Strategy (F.L i))) :
    LogLimsupLE (N F) (fun i => seedHits F i (s i))
      (fun i => (s i).length * N F i) (Gap C V) := by
  intro r t ht hr
  obtain ⟨j,h⟩ := adaptiveLimsup F C V tests lists r t ht hr
  refine ⟨j,fun i hi => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (seedBound F i (s i)) t))
  rw [Nat.mul_pow, Nat.mul_assoc, Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (h i hi)

/-- When the normalized budget is bounded by a/m < 2 and the guess is
    unique, eventually P^(3*m) N ≤ 1. No rate predicate is needed. -/
theorem subcritical (F : Family) (a m : Nat) (hm : 0 < m)
    (ha : a < 2*m) (single : ∀ i, F.L i = 1)
    (cost : Eventually (fun i => (F.k i)^(F.q i*m) ≤ (N F i)^a)) :
    Eventually (fun i => (optimum F i)^(3*m) * N F i ≤ (N F i)^(3*m)) := by
  obtain ⟨i,ik⟩ := F.grows (cutoff (3*(3*m)))
  obtain ⟨j,ij⟩ := cost
  refine ⟨i+j, ?_⟩
  intro u hu
  have h := Nat.pow_le_pow_left (ij u (by omega)) 3
  rw [← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm m 3, ← Nat.pow_mul] at h
  have hl : F.L u ^ (3*m) ≤ (N F u)^0 := by simp [single]
  have g := rationalBound (by omega : 0 < 3*m) (ik u (by omega)) (F.half u) h hl
    (by omega : a*3 + 2*0 + 2*1 < 2*(3*m))
  rw [Nat.pow_one] at g
  exact g

/-- Actual convergence to zero, expressed against every dyadic tolerance. -/
theorem belowTwo (F : Family) (a m : Nat) (hm : 0 < m)
    (ha : a < 2*m) (single : ∀ i, F.L i = 1)
    (cost : Eventually (fun i => (F.k i)^(F.q i*m) ≤ (N F i)^a)) :
    ∀ D : Nat, Eventually (fun i => 2^D * optimum F i ≤ N F i) := by
  intro D
  obtain ⟨i,ik⟩ := F.grows (D*(3*m))
  obtain ⟨j,ip⟩ := subcritical F a m hm ha single cost
  refine ⟨i+j, ?_⟩
  intro u hu
  obtain ⟨h,_,pop,hh⟩ := populationBound (F.positive u) (F.half u)
  have e : D*(3*m) ≤ F.k u*(h-1) :=
    Nat.le_trans (ik u (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have hb : 2^(D*(3*m)) ≤ N F u :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) e) pop
  apply (Nat.pow_le_pow_iff_left (by omega : 3*m ≠ 0)).mp
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hb) (ip u (by omega))

end
end QGT.Rate

/- Section 3.2. The following finite inequalities eliminate the need to
   exchange a limit and a maximum over possible local support sizes. -/
namespace QGT.Rate
noncomputable section

theorem binomStep (n j : Nat) :
    (j+1)*binom (n+1) (j+1) = (n+1)*binom n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [binom]
  | succ n ih =>
    rw [binom]
    cases j with
    | zero =>
      have h := ih 0
      simp only [Nat.one_mul, Nat.zero_add] at h
      have e : binom (n+1) 0 = binom n 0 := by rw [binom]
      rw [Nat.one_mul, h, e, Nat.succ_mul (n+1)]
    | succ j =>
      rw [Nat.mul_add, ih (j+1), Nat.succ_mul (j+1), ih j, Nat.succ_mul (n+1)]
      have h : binom (n+1) (j+1) = binom n (j+1) + binom n j := by rw [binom]
      rw [h, Nat.mul_add]
      omega

theorem adjacentRatio {a b : Nat} (h : a ≤ b) (j : Nat) :
    binom a (j+1)*binom b j ≤ binom a j*binom b (j+1) := by
  have step (x : Nat) :
      (j+1)*(binom x (j+1)+binom x j) = (x+1)*binom x j := by
    have hx := binomStep x j
    rw [binom] at hx
    exact hx
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  have e : (j+1)*(binom a (j+1)+binom a j)*binom b j ≤
      (j+1)*(binom b (j+1)+binom b j)*binom a j := by
    rw [step, step, Nat.mul_assoc, Nat.mul_assoc (b+1), Nat.mul_comm (binom b j) (binom a j)]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add (j+1), Nat.mul_add (j+1), Nat.add_mul _ _ (binom b j), Nat.add_mul ((j+1)*binom b (j+1)) _ (binom a j), Nat.mul_right_comm (j+1) (binom b j),
    Nat.mul_right_comm (j+1) (binom b (j+1))] at e
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.le_of_add_le_add_right e

theorem exchangeStep {a b : Nat} (h : a ≤ b) (j : Nat) :
    binom a j*binom (b+1) j ≤ binom (a+1) j*binom b j := by
  cases j with
  | zero => simp [binom]
  | succ j =>
    have x : binom (b+1) (j+1) = binom b (j+1)+binom b j := by rw [binom]
    have y : binom (a+1) (j+1) = binom a (j+1)+binom a j := by rw [binom]
    rw [x,y,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_refl _) (adjacentRatio h j)

theorem exchangeMono {n s u : Nat} (le : s ≤ u) (half : 2*u ≤ n) (j : Nat) :
    binom s j*binom (n-s) j ≤ binom u j*binom (n-u) j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step u _ ih =>
    apply Nat.le_trans (ih (by omega))
    rw [show n-u = (n-(u+1))+1 by omega]
    exact exchangeStep (by omega) j

/-- Weights are arbitrary nonnegative integers, for example collision
    probabilities raised to the number of rows with a common denominator.
    Term zero is omitted so the sum represents competing supports. -/
def competitors (n s : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => competitors n s w j + binom s (j+1)*binom (n-s) (j+1)*w (j+1)

theorem uniformBlock {n s u : Nat} (le : s ≤ u) (half : 2*u ≤ n)
    (w : Nat → Nat) (J : Nat) :
    competitors n s w J ≤ competitors n u w J := by
  induction J with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (exchangeMono le half (j+1)))

end
end QGT.Rate

/- An analytic corollary of uniformCount. All logarithm ratios are
   invariant under a common change of base. -/
namespace QGT.Rate
noncomputable section
open Filter Topology

theorem binom_choose (n k : ℕ) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => rw [binom, ih, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k => rw [binom, ih, ih, Nat.choose_succ_succ, Nat.add_comm]

def H (F : Family) (i : ℕ) := Real.log (N F i : ℝ)
def prob (F : Family) (i : ℕ) := (optimum F i : ℝ) / (N F i : ℝ)
def rate (F : Family) (i : ℕ) := Real.log (prob F i) / H F i
def budgetRate (F : Family) (i : ℕ) := F.q i * Real.log (F.k i : ℝ) / H F i
def listRate (F : Family) (i : ℕ) := Real.log (F.L i : ℝ) / H F i

theorem Hpos (F : Family) (i : ℕ) : 0 < H F i := by
  apply Real.log_pos
  exact_mod_cast (show 1 < N F i from Nlarge F i)

theorem log_prob (F : Family) (i : ℕ) :
    Real.log (prob F i) = Real.log (optimum F i : ℝ) - H F i := by
  have a := optimumPositive F i
  have b : 0 < N F i := Nat.lt_of_succ_le (Nat.le_trans (by decide) (Nlarge F i))
  exact Real.log_div (by positivity) (by positivity)

theorem rate_range (F : Family) (i : ℕ) : -1 ≤ rate F i ∧ rate F i ≤ 0 := by
  have a : (1 : ℝ) ≤ optimum F i := by exact_mod_cast (show 1 ≤ optimum F i from optimumPositive F i)
  have b : (optimum F i : ℝ) ≤ N F i := by
    exact_mod_cast (show optimum F i ≤ N F i from bestLE _ _ _ _)
  have h : Real.log (optimum F i : ℝ) ≤ H F i := Real.log_le_log (by linarith) b
  unfold rate
  rw [log_prob, le_div_iff₀ (Hpos F i), div_le_iff₀ (Hpos F i)]
  constructor <;> linarith [Real.log_nonneg a]

theorem scaled (F : Family) {T i : ℕ} (ht : 0 < T) (hk : cutoff T ≤ F.k i) :
    2 * (T : ℝ) * rate F i ≤
      ((T : ℝ) + 1) * budgetRate F i + 1 + 2 * T * listRate F i - 2 * T := by
  have u : optimum F i ^ (2*T) ≤ F.k i ^ ((T+1)*F.q i) * N F i * F.L i ^ (2*T) :=
    uniformCount ht hk (F.half i) _ (Classical.choose (maximizer _ _ _ _))
  have v : (optimum F i : ℝ) ^ (2*T) ≤
      (F.k i : ℝ) ^ ((T+1)*F.q i) * (N F i : ℝ) * (F.L i : ℝ) ^ (2*T) := by
    exact_mod_cast u
  have hp := optimumPositive F i
  have kp := F.positive i
  have lp := F.nonempty i
  have np : 0 < N F i := lt_of_lt_of_le (by decide : 0 < 2) (Nlarge F i)
  have e := Real.log_le_log (by positivity) v
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at e
  push_cast at e
  have he : Real.log (N F i : ℝ) = H F i := rfl
  rw [he] at e
  unfold rate budgetRate listRate
  rw [log_prob, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  have hh := Hpos F i
  have one : (1 : ℝ) = H F i / H F i := (div_self hh.ne').symm
  have two : 2 * (T : ℝ) = 2 * (T : ℝ) * H F i / H F i :=
    (mul_div_cancel_right₀ _ hh.ne').symm
  calc
    _ ≤ (((T : ℝ)+1) * (F.q i * Real.log (F.k i : ℝ)) + H F i +
          2 * T * Real.log (F.L i : ℝ) - 2 * T * H F i) / H F i := by
        apply div_le_div_of_nonneg_right _ hh.le
        linarith only [e]
    _ = _ := by
      rw [sub_div, add_div, add_div, ← one, ← two]

/-- The real-valued strong converse for optimal uniform-average list success.
    First let the instance index tend to infinity for a fixed integer T,
    then let the precision increase. The zero-budget case is included. -/
theorem realLimsup (F : Family) {c v : ℝ}
    (hc : Tendsto (budgetRate F) atTop (𝓝 c))
    (hv : Tendsto (listRate F) atTop (𝓝 v)) :
    limsup (rate F) atTop ≤ -max (1 - c/2 - v) 0 := by
  have cob := isCoboundedUnder_le_of_le (atTop : Filter ℕ)
    (fun i => (rate_range F i).1)
  have zero : limsup (rate F) atTop ≤ 0 :=
    limsup_le_of_le cob (Filter.Eventually.of_forall fun i => (rate_range F i).2)
  have precision (T : ℕ) (ht : 0 < T) :
      limsup (rate F) atTop ≤ c/2 + v - 1 + ((c+1)/2) / T := by
    have t : (0 : ℝ) < T := by exact_mod_cast ht
    have t2 : (0 : ℝ) < 2*T := by positivity
    have conv := ((((hc.const_mul ((T : ℝ)+1)).add_const 1).add
      (hv.const_mul (2*(T : ℝ)))).sub_const (2*(T : ℝ))).div_const (2*(T : ℝ))
    have ev : ∀ᶠ i in atTop, rate F i ≤
        (((T : ℝ)+1)*budgetRate F i + 1 + 2*T*listRate F i - 2*T)/(2*T) := by
      apply (eventually_atTop.2 (F.grows (cutoff T))).mono
      intro i hi
      rw [le_div_iff₀ t2, mul_comm]
      exact scaled F ht hi
    have b := (limsup_le_limsup ev cob conv.isBoundedUnder_le).trans_eq conv.limsup_eq
    apply b.trans
    have cancel : ((c+1)/2)/(T : ℝ)*(2*T) = c+1 := by
      rw [mul_comm (2 : ℝ) (T : ℝ), ← mul_assoc, div_mul_cancel₀ _ t.ne']
      ring
    rw [div_le_iff₀ t2, add_mul (c / 2 + v - 1), cancel]
    exact le_of_eq (by ring)
  have conv : Tendsto (fun T : ℕ => c/2 + v - 1 + ((c+1)/2)/(T : ℝ))
      atTop (𝓝 (c/2 + v - 1)) := by
    have e : Tendsto (fun T : ℕ => ((c+1)/2)/(T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using e.const_add (c/2 + v - 1)
  have first := ge_of_tendsto conv ((eventually_gt_atTop 0).mono precision)
  rcases le_total (1 - c/2 - v) 0 with h | h
  · rw [max_eq_right h, neg_zero]
    exact zero
  · rw [max_eq_left h]
    linarith only [first]

def bitsLog (x : ℝ) : ℝ := Real.log x / Real.log 2

def entropyBits (F : Family) (i : ℕ) :=
  bitsLog ((F.n i).choose (F.k i) : ℝ)

theorem logRatio (F : Family) (i : ℕ) (q x : ℝ) :
    q * bitsLog x / entropyBits F i = q * Real.log x / H F i := by
  unfold entropyBits bitsLog H N
  rw [binom_choose, ← mul_div_assoc, div_div_div_cancel_right₀]
  exact (Real.log_pos (show (1:ℝ) < 2 by exact one_lt_two)).ne'

theorem logRatioOne (F : Family) (i : ℕ) (x : ℝ) :
    bitsLog x / entropyBits F i = Real.log x / H F i := by
  simpa only [one_mul] using logRatio F i 1 x

/-- Exact statement with base-two logarithms and the library binomial coefficient. -/
theorem adaptiveStrongConverse (F : Family) {c v : ℝ}
    (hc : Tendsto (fun i => F.q i * bitsLog (F.k i) / entropyBits F i) atTop (𝓝 c))
    (hv : Tendsto (fun i => bitsLog (F.L i) / entropyBits F i) atTop (𝓝 v)) :
    limsup (fun i => bitsLog (prob F i) / entropyBits F i) atTop ≤
      -max (1 - c/2 - v) 0 := by
  simp only [logRatio, logRatioOne] at hc hv ⊢
  exact realLimsup F hc hv

end
end QGT.Rate

/- Finite random designs for known-weight quantitative group testing. -/
namespace QGT.Design
open Finset
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]

def layer (α : Type) [Fintype α] (k : ℕ) := (univ : Finset α).powersetCard k

def exchange (x y : Finset α) := (x \ y).card

omit [Fintype α] in
theorem eq_exchange {x y : Finset α} (h : x.card = y.card) :
    (y \ x).card = (x \ y).card := by
  rw [card_sdiff, card_sdiff, inter_comm, h]

theorem shell {k : ℕ} (x : Finset α) (hx : x.card = k) (j : ℕ) :
    #((layer α k).filter (fun y => exchange x y = j)) =
      k.choose j * (Fintype.card α - k).choose j := by
  let outside := (univ : Finset α) \ x
  have o : outside.card = Fintype.card α - k := by
    rw [show outside = univ \ x from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hx]
  have tgt : #(x.powersetCard j ×ˢ outside.powersetCard j) =
      k.choose j * (Fintype.card α - k).choose j := by
    rw [card_product, card_powersetCard, card_powersetCard, hx, o]
  rw [← tgt]
  refine card_bij' (fun y _ => (x \ y, y \ x)) (fun p _ => (x \ p.1) ∪ p.2) ?_ ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    have h := mem_powersetCard.mp hy1
    unfold exchange at hy2
    have e := eq_exchange (x := x) (y := y) (hx.trans h.2.symm)
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, hy2⟩,
      mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨mem_univ z,(mem_sdiff.mp hz).2⟩,e.trans hy2⟩⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_product, mem_powersetCard, outside] at hp
    obtain ⟨⟨ha,ca⟩,hb,cb⟩ := hp
    have dis : Disjoint (x \ a) b := by
      apply disjoint_left.mpr
      intro z hz hw
      exact (mem_sdiff.mp (hb hw)).2 (mem_sdiff.mp hz).1
    have eq : x \ ((x \ a) ∪ b) = a := by
      ext z
      have az : z ∈ a → z ∈ x := fun h => ha h
      have bz : z ∈ b → z ∉ x := fun h => (mem_sdiff.mp (hb h)).2
      simp only [mem_sdiff, mem_union]
      tauto
    apply mem_filter.mpr
    constructor
    · apply mem_powersetCard.mpr
      refine ⟨subset_univ _, ?_⟩
      rw [card_union_of_disjoint dis, cb, ← ca, card_sdiff_add_card_eq_card ha, hx]
    · exact (congrArg Finset.card eq).trans ca
  · intro y _
    ext z
    simp only [mem_union, mem_sdiff]
    tauto
  · rintro ⟨a,b⟩ hp
    simp only [mem_product, mem_powersetCard, outside] at hp
    apply Prod.ext <;> ext z <;>
      have az : z ∈ a → z ∈ x := fun h => hp.1.1 h
    all_goals
      have bz : z ∈ b → z ∉ x := fun h => (mem_sdiff.mp (hp.2.1 h)).2
      simp only [mem_union, mem_sdiff]
      tauto

def readRow (r x : Finset α) := (r ∩ x).card

omit [Fintype α] in
theorem reduceRow (x y r : Finset α) :
    readRow r x = readRow r y ↔ readRow r (x \ y) = readRow r (y \ x) := by
  have decomp (a b : Finset α) : readRow r a =
      readRow r (a \ b) + (r ∩ (a ∩ b)).card := by
    unfold readRow
    rw [show r ∩ (a \ b) = (r ∩ a) \ b by ext; simp; tauto,
      ← inter_assoc, card_sdiff_add_card_inter]
  rw [decomp x y, decomp y x, inter_comm x y, Nat.add_right_cancel_iff]

omit [Fintype α] in
theorem splitCard (a b r : Finset α) (h : Disjoint a b) :
    ((r ∩ a) ∪ (b \ r)).card = (r ∩ a).card + (b \ r).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ hz hw =>
    disjoint_left.mp h (mem_inter.mp hz).2 (mem_sdiff.mp hw).1

theorem rowCount (a b : Finset α) (h : Disjoint a b) {j : ℕ}
    (ha : a.card = j) (hb : b.card = j) :
    #((univ : Finset (Finset α)).filter (fun r => readRow r a = readRow r b)) =
      Nat.centralBinom j * 2^(Fintype.card α - 2*j) := by
  let u := a ∪ b
  let v := (univ : Finset α) \ u
  have cu : u.card = 2*j := by rw [show u = a ∪ b from rfl,card_union_of_disjoint h,ha,hb,two_mul]
  have tgt : #(u.powersetCard j ×ˢ v.powerset) =
      Nat.centralBinom j * 2^(Fintype.card α - 2*j) := by
    unfold v
    rw [card_product, card_powersetCard, card_powerset, card_sdiff_of_subset (subset_univ _),
        card_univ, cu, Nat.centralBinom_eq_two_mul_choose]
  rw [← tgt]
  refine card_bij' (fun r _ => ((r ∩ a) ∪ (b \ r),r \ u))
    (fun p _ => (p.1 ∩ a) ∪ (b \ p.1) ∪ p.2) ?_ ?_ ?_ ?_
  · intro r hr
    have e : (r ∩ a).card = (r ∩ b).card := (mem_filter.mp hr).2
    apply mem_product.mpr
    constructor
    · apply mem_powersetCard.mpr
      constructor
      · intro z hz
        unfold u
        simp only [mem_union,mem_inter,mem_sdiff] at hz ⊢
        tauto
      · rw [splitCard a b r h, e, inter_comm, card_inter_add_card_sdiff, hb]
    · exact mem_powerset.mpr fun z hz => mem_sdiff.mpr ⟨mem_univ z,(mem_sdiff.mp hz).2⟩
  · rintro ⟨s,t⟩ hp
    have cs := (mem_powersetCard.mp (mem_product.mp hp).1).2
    have su := (mem_powersetCard.mp (mem_product.mp hp).1).1
    have tv := mem_powerset.mp (mem_product.mp hp).2
    have ea : ((s ∩ a) ∪ (b \ s) ∪ t) ∩ a = s ∩ a := by
      ext z
      have d : z ∈ a → z ∉ b := fun za => disjoint_left.mp h za
      have f : z ∈ t → z ∉ a ∪ b := fun zt => (mem_sdiff.mp (tv zt)).2
      simp only [mem_union] at f
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    have eb : ((s ∩ a) ∪ (b \ s) ∪ t) ∩ b = b \ s := by
      ext z
      have d : z ∈ a → z ∉ b := fun za => disjoint_left.mp h za
      have f : z ∈ t → z ∉ a ∪ b := fun zt => (mem_sdiff.mp (tv zt)).2
      simp only [mem_union] at f
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    have sub : s \ b = s ∩ a := by
      ext z
      have d : z ∈ a → z ∉ b := fun za => disjoint_left.mp h za
      have f : z ∈ s → z ∈ a ∪ b := fun zs => su zs
      simp only [mem_union] at f
      simp only [mem_inter,mem_sdiff]
      tauto
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change (((s ∩ a) ∪ (b \ s) ∪ t) ∩ a).card = (((s ∩ a) ∪ (b \ s) ∪ t) ∩ b).card
    rw [ea,eb,← sub,card_sdiff,card_sdiff,inter_comm b s,cs,hb]
  · intro r _
    ext z
    have d : z ∈ a → z ∉ b := fun za => disjoint_left.mp h za
    simp only [u,mem_union,mem_inter,mem_sdiff]
    tauto
  · rintro ⟨s,t⟩ hp
    have su := (mem_powersetCard.mp (mem_product.mp hp).1).1
    have tv := mem_powerset.mp (mem_product.mp hp).2
    apply Prod.ext <;> ext z
    all_goals
      have d : z ∈ a → z ∉ b := fun za => disjoint_left.mp h za
      have f : z ∈ s → z ∈ a ∪ b := fun zs => su zs
      have g : z ∈ t → z ∉ a ∪ b := fun zt => (mem_sdiff.mp (tv zt)).2
      simp only [mem_union] at f g
      simp only [u,mem_union,mem_inter,mem_sdiff]
      tauto

abbrev MatrixRows (α : Type) (q : ℕ) := Fin q → Finset α
def answers {q : ℕ} (A : MatrixRows α q) (x : Finset α) := fun i => readRow (A i) x
def p (j : ℕ) : ℝ := (Nat.centralBinom j : ℝ) / 4^j

theorem equalRows (q : ℕ) (x y : Finset α) (h : x.card = y.card) :
    (#((univ : Finset (MatrixRows α q)).filter (fun A => answers A x = answers A y)) : ℝ) /
      Fintype.card (MatrixRows α q) = p (exchange x y) ^ q := by
  let R := (univ : Finset (Finset α)).filter (fun r => readRow r (x \ y) = readRow r (y \ x))
  have same : (univ : Finset (MatrixRows α q)).filter (fun A => answers A x = answers A y) =
      Fintype.piFinset (fun _ : Fin q => R) := by
    ext A
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,R,answers,funext_iff]
    exact forall_congr' (fun i => reduceRow x y (A i))
  have dis : Disjoint (x \ y) (y \ x) := by
    apply disjoint_left.mpr
    intro z hz hw
    exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).1
  have e : (y \ x).card = exchange x y := eq_exchange h
  have cap : 2*exchange x y ≤ Fintype.card α := by
    have hu := card_le_univ ((x \ y) ∪ (y \ x))
    rwa [card_union_of_disjoint dis,e,show (x \ y).card = exchange x y from rfl,← two_mul] at hu
  have id : (2 : ℝ)^Fintype.card α =
      4^exchange x y * 2^(Fintype.card α - 2*exchange x y) := by
    conv_lhs => rw [← Nat.add_sub_of_le cap, pow_add, pow_mul]
    rw [show (2 : ℝ)^2 = 4 by norm_num]
  have rc : R.card = Nat.centralBinom (exchange x y) * 2^(Fintype.card α - 2*exchange x y) :=
    rowCount _ _ dis rfl e
  rw [same, Fintype.card_piFinset_const, rc, Fintype.card_fun, Fintype.card_fin, Fintype.card_finset]
  push_cast
  rw [id, ← div_pow, mul_div_mul_right _ _ (by positivity)]
  rfl

def meanSize (n k q : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), ((k.choose j * (n-k).choose j : ℕ) : ℝ) * p j ^ q

def consistent {q : ℕ} (A : MatrixRows α q) (k : ℕ) (z : Fin q → ℕ) :=
  (layer α k).filter (fun y => z = answers A y)

def M {q : ℕ} (A : MatrixRows α q) (k : ℕ) (x : Finset α) :=
  (consistent A k (answers A x)).card

theorem meanIdentity (q k : ℕ) (x : Finset α) (hx : x.card = k) :
    (∑ A : MatrixRows α q, (M A k x : ℝ)) / Fintype.card (MatrixRows α q) =
      meanSize (Fintype.card α) k q := by
  have expand (A : MatrixRows α q) : (M A k x : ℝ) =
      ∑ y ∈ layer α k, if answers A x = answers A y then (1 : ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [expand]
  rw [sum_comm, sum_div]
  have maps : ∀ y ∈ layer α k, exchange x y ∈ range (k+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_card (show x \ y ⊆ x from sdiff_subset)).trans_eq hx))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j _
  have same (y : Finset α) (hy : y ∈ (layer α k).filter (fun z => exchange x z = j)) :
      (∑ A : MatrixRows α q, if answers A x = answers A y then (1 : ℝ) else 0) /
        Fintype.card (MatrixRows α q) = p j ^ q := by
    obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
    have ty := (mem_powersetCard.mp hy1).2
    rw [sum_boole, equalRows _ _ _ (hx.trans ty.symm), hy2]
  rw [sum_congr rfl same, sum_const, shell x hx, nsmul_eq_mul]

/-- Fraction decoded from a fiber of size m by retaining min(m,L) words. -/
def share (m L : ℕ) : ℝ := (↑(min m L) : ℝ) / m

theorem share_ge {m L : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ L) :
    (L : ℝ) / (L + (m : ℝ) - 1) ≤ share m L := by
  have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have d : (0 : ℝ) < L + (m : ℝ) - 1 := by linarith
  unfold share
  rcases le_total m L with h|h
  · rw [min_eq_left h, div_self (by linarith : (m : ℝ) ≠ 0)]
    exact (div_le_iff₀ d).mpr (by linarith)
  · rw [min_eq_right h]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem share_tangent {m L : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ L) (D : ℝ) :
    (2*D - ((L : ℝ) + m - 1))*L ≤ D^2 * share m L := by
  have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have d : (0 : ℝ) < L + (m : ℝ) - 1 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (share_ge hm hl) (sq_nonneg D))
  rw [← mul_div_assoc, le_div_iff₀ d]
  linarith only [mul_nonneg (sq_nonneg (D - ((L : ℝ) + m - 1))) (Nat.cast_nonneg (α := ℝ) L)]

theorem mean_ge_one (n k q : ℕ) : 1 ≤ meanSize n k q := by
  unfold meanSize
  rw [sum_range_succ']
  have p0 : p 0 = 1 := by simp [p, Nat.centralBinom_eq_two_mul_choose]
  simp only [p0, Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul]
  apply le_add_of_nonneg_left
  apply sum_nonneg
  intro i _
  unfold p
  positivity

theorem size_pos {q k : ℕ} (x : Finset α) (hx : x.card = k) (A : MatrixRows α q) :
    1 ≤ M A k x :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hx⟩,rfl⟩⟩

def bound (n k q L : ℕ) : ℝ := L / ((L : ℝ) + meanSize n k q - 1)

/-- Equation (11) in cross-multiplied form. -/
theorem share_sum (q k L : ℕ) (hl : 1 ≤ L) (x : Finset α) (hx : x.card = k) :
    (Fintype.card (MatrixRows α q) : ℝ) * bound (Fintype.card α) k q L ≤
      ∑ A : MatrixRows α q, share (M A k x) L := by
  let μ := meanSize (Fintype.card α) k q
  let D := (L : ℝ) + μ - 1
  let N : ℝ := Fintype.card (MatrixRows α q)
  have np : 0 < N := by
    unfold N
    exact_mod_cast (Fintype.card_pos (α := MatrixRows α q))
  have dp : 0 < D := by
    have b : (1 : ℝ) ≤ L := by exact_mod_cast hl
    have h : 1 ≤ μ := mean_ge_one _ _ _
    unfold D
    linarith
  have e : (∑ A : MatrixRows α q, (M A k x : ℝ)) = μ * N :=
    (div_eq_iff np.ne').mp (meanIdentity q k x hx)
  have t := sum_le_sum (s := (univ : Finset (MatrixRows α q)))
    (fun A _ => share_tangent (size_pos x hx A) hl D)
  rw [← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, e,
      sum_const, sum_const, sum_const, card_univ, nsmul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul, ← mul_sum] at t
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos dp)
  change D^2 * (N * ((L : ℝ)/D)) ≤ _
  apply le_trans _ t
  change _ ≤ (N*(2*D) - (N*↑L + μ*N - N*1)) * L
  rw [← mul_assoc, ← mul_div_assoc, sq, mul_assoc D D N, mul_comm D (D*N),
    mul_assoc (D*N) D, mul_comm D (L : ℝ), ← mul_assoc, mul_div_cancel_right₀ _ dp.ne']
  unfold D
  exact le_of_eq (by ring)

/-- Select one list for each possible observation. -/
theorem decode_exists {q : ℕ} (A : MatrixRows α q) (k L : ℕ) :
    ∃ dec : (Fin q → ℕ) → Finset (Finset α),
      (∀ z, dec z ⊆ consistent A k z ∧ (dec z).card ≤ L) ∧
      ((#((layer α k).filter (fun x => x ∈ dec (answers A x)))) : ℝ) =
        ∑ x ∈ layer α k, share (M A k x) L := by
  have pick (z : Fin q → ℕ) : ∃ s : Finset (Finset α), s ⊆ consistent A k z ∧
      s.card = min (consistent A k z).card L := by
    obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr (min_le_left (consistent A k z).card L)
    exact ⟨s,mem_powersetCard.mp hs⟩
  let dec := fun z => Classical.choose (pick z)
  have spec (z) := Classical.choose_spec (pick z)
  refine ⟨dec, fun z => ⟨(spec z).1, (spec z).2.trans_le (min_le_right _ _)⟩, ?_⟩
  let Z := (layer α k).image (answers A)
  have maps : ∀ x ∈ layer α k, answers A x ∈ Z := fun x hx => mem_image_of_mem _ hx
  rw [← sum_boole, ← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps
        (fun x => share (M A k x) L)]
  apply sum_congr rfl
  intro z hz
  let S := (layer α k).filter (fun x => answers A x = z)
  have e : S = consistent A k z := by
    apply filter_congr
    intro x _
    exact eq_comm
  have hp : 0 < (consistent A k z).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hit : S.filter (fun x => x ∈ dec z) = dec z := by
    ext x
    rw [mem_filter, e]
    exact and_iff_right_of_imp (fun h => (spec z).1 h)
  have lhs (x : Finset α) (hx : x ∈ S) :
      (if x ∈ dec (answers A x) then (1:ℝ) else 0) = if x ∈ dec z then 1 else 0 := by
    rw [(mem_filter.mp hx).2]
  have rhs (x : Finset α) (hx : x ∈ S) :
      share (M A k x) L = share (consistent A k z).card L := by
    unfold M
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl lhs, sum_congr rfl rhs, sum_boole, hit, sum_const, e, nsmul_eq_mul]
  have hd : (dec z).card = min (consistent A k z).card L := (spec z).2
  rw [hd,share,mul_div_cancel₀ _ (by positivity)]

/-- One deterministic nonadaptive matrix and one list decoder at all outputs.
    The bound is on the exact fraction of the weight-k layer recovered. -/
theorem finiteAchievability (n k q L : ℕ) (hk : k ≤ n) (hl : 1 ≤ L) :
    ∃ (A : MatrixRows (Fin n) q) (dec : (Fin q → ℕ) → Finset (Finset (Fin n))),
      (∀ z, dec z ⊆ consistent A k z ∧ (dec z).card ≤ L) ∧
      bound n k q L ≤ ((#((layer (Fin n) k).filter
        (fun x => x ∈ dec (answers A x)))) : ℝ) / (n.choose k : ℝ) := by
  have h (x : Finset (Fin n)) (hx : x ∈ layer (Fin n) k) :
      (Fintype.card (MatrixRows (Fin n) q) : ℝ) * bound n k q L ≤
        ∑ A : MatrixRows (Fin n) q, share (M A k x) L := by
    simpa only [Fintype.card_fin] using share_sum q k L hl x (mem_powersetCard.mp hx).2
  have countLayer : (layer (Fin n) k).card = n.choose k := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]
  have avg : (∑ _A : MatrixRows (Fin n) q, bound n k q L * (n.choose k : ℝ)) ≤
      ∑ A : MatrixRows (Fin n) q, ∑ x ∈ layer (Fin n) k, share (M A k x) L := by
    rw [sum_comm (s := (univ : Finset (MatrixRows (Fin n) q))) (t := layer (Fin n) k)]
    apply le_trans _ (sum_le_sum h)
    rw [sum_const, sum_const, card_univ, countLayer, nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨A,_,ha⟩ := exists_le_of_sum_le univ_nonempty avg
  obtain ⟨dec,hd,eq⟩ := decode_exists A k L
  refine ⟨A,dec,hd,?_⟩
  rw [eq, le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk : (0:ℝ) < n.choose k)]
  exact ha

theorem p_nonneg (j : ℕ) : 0 ≤ p j := by unfold p; positivity

theorem step_p (j : ℕ) : (2*((j:ℝ)+1)) * p (j+1) = (2*j+1) * p j := by
  have h : ((j:ℝ)+1) * Nat.centralBinom (j+1) =
      2 * (2*(j:ℝ)+1) * Nat.centralBinom j := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold p
  rw [pow_succ, ← mul_div_assoc, ← mul_div_assoc, mul_assoc 2, h]
  rw [show (2:ℝ) * (2*(2*j+1)*Nat.centralBinom j) = (2*j+1) * Nat.centralBinom j * 4 by ring]
  exact mul_div_mul_right _ _ (by positivity)

theorem half_p {j : ℕ} (hj : 1 ≤ j) : p j ≤ 1/2 := by
  induction hj with
  | refl => norm_num [p, Nat.centralBinom_eq_two_mul_choose]
  | @step j _ ih =>
    have ne := p_nonneg j
    apply le_trans _ ih
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*((j:ℝ)+1) by positivity)
    rw [step_p]
    linarith

theorem square_p (j : ℕ) : ((j:ℝ)+1)*p j ^ 2 ≤ 1 := by
  induction j with
  | zero => norm_num [p,Nat.centralBinom_eq_two_mul_choose]
  | succ j ih =>
    push_cast
    have pos : (0:ℝ) < (2*((j:ℝ)+1))^2 := by positivity
    apply le_of_mul_le_mul_left _ pos
    have e := congrArg (fun x : ℝ => x^2) (step_p j)
    have eps : (0:ℝ) ≤ (3*(j:ℝ)+2) * p j ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left ih pos.le, eps,
      congrArg (fun x : ℝ => ((j:ℝ)+1+1) * x) e]

open Real

def penalty (t : ℝ) := (t - 3 * log t) / 2

theorem far {k j : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) (et : log k = t)
    (hj : (k : ℝ) < j*t^3) : p j ≤ exp (-penalty t) := by
  have kp : (0 : ℝ) < k := by positivity
  have e : exp (2*penalty t) = (k:ℝ) / t^3 := by
    rw [penalty, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← show log (t^3) = 3*log t by rw [log_pow]; norm_num,
      ← show log ((k : ℝ)/t^3) = t - log (t^3) by rw [log_div kp.ne' (by positivity),et],
      Real.exp_log (by positivity)]
  have b : exp (2*penalty t) ≤ (j:ℝ)+1 := by
    rw [e]
    exact le_trans ((div_lt_iff₀ (by positivity : 0 < t^3)).mpr hj).le (by linarith)
  have h := le_trans (mul_le_mul_of_nonneg_right b (sq_nonneg (p j))) (square_p j)
  have hh : (exp (penalty t) * p j)^2 ≤ 1 := by
    rw [mul_pow, sq (exp _), ← exp_add, ← two_mul]
    exact h
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), mul_comm]
  nlinarith

def coeff (n k j : ℕ) := ((k.choose j * (n-k).choose j : ℕ) : ℝ)

theorem near (n k j q : ℕ) (hk : 0 < k) (hn : k ≤ n) (hj : 1 ≤ j)
    (R : ℝ) (hr : 3 * (j:ℝ) * log n ≤ R) :
    coeff n k j * p j^q ≤ exp (R-q*log 2) / k := by
  have np : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  have count : k.choose j * (n-k).choose j * k ≤ n^(3*j) := by
    rw [show 3*j = j+j+j by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.choose_le_choose j hn).trans (Nat.choose_le_pow _ _))
      ((Nat.choose_le_choose j (Nat.sub_le n k)).trans (Nat.choose_le_pow _ _)))
      (hn.trans (Nat.le_self_pow (by omega) _))
  have b : coeff n k j * (k:ℝ) ≤ exp R := by
    apply le_trans (b := (n:ℝ)^(3*j))
    · unfold coeff; exact_mod_cast count
    · apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [log_pow]
      push_cast
      exact hr
  have d : (1/2:ℝ)^q = exp (-(q*log 2)) := by
    rw [exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div, inv_pow]
  have w := mul_le_mul b (pow_le_pow_left₀ (p_nonneg j) (half_p hj) q)
    (pow_nonneg (p_nonneg j) _) (exp_pos _).le
  rw [d, ← exp_add] at w
  rw [le_div_iff₀ (by positivity : (0:ℝ) < k),mul_right_comm, sub_eq_add_neg]
  exact w

def C : ℝ := 3 * (2 / log 2 + 1)
theorem short_scale {j k : ℕ} {t H a : ℝ} (_hk : (0 : ℝ) < k)
    (ht : 1 ≤ t) (_hH : 0 < H) (ha : 0 ≤ a)
    (h : (k:ℝ)*a ≤ (2 / log 2 + 1)*t*H) (hj : (j:ℝ)*t^3 ≤ k) :
    3 * (j:ℝ) * a ≤ C / t^2 * H := by
  have pos : 0 < t := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < t^2)]
  apply le_of_mul_le_mul_right _ pos
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hj ha,h]

theorem total_coeff (n k : ℕ) (hn : k ≤ n) :
    (∑ j ∈ range (k+1), coeff n k j) = (n.choose k : ℝ) := by
  have h : ((univ : Finset (Fin n)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨x,hx⟩ := h
  have e := (mem_powersetCard.mp hx).2
  have maps : ∀ y ∈ layer (Fin n) k, exchange x y ∈ range (k+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_card (show x \ y ⊆ x from sdiff_subset)).trans_eq e))
  have g := sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, shell x e, Fintype.card_fin] at g
  rw [layer,card_powersetCard,card_univ,Fintype.card_fin] at g
  exact g

def raw (n k q : ℕ) := meanSize n k q - 1

theorem raw_estimate (n k q : ℕ) (hk : 0 < k) (hn : k ≤ n) (t H : ℝ)
    (ht : 1 ≤ t) (et : log k = t) (hH : 0 < H)
    (h : (k:ℝ)*log n ≤ (2 / log 2 + 1)*t*H) :
    raw n k q ≤ exp (C / t^2 * H - q * log 2) +
       (n.choose k : ℝ) * exp (-(q * penalty t)) := by
  let R := C / t^2 * H
  let B := exp (R - q * log 2)
  let W := exp (-(q * penalty t))
  have each (i : ℕ) :
      coeff n k (i+1) * p (i+1)^q ≤ B / k + coeff n k (i+1) * W := by
    have c0 : 0 ≤ coeff n k (i+1) := by unfold coeff; positivity
    have w0 : 0 ≤ W := (exp_pos _).le
    rcases le_or_gt (((i+1:ℕ):ℝ)*t^3) (k:ℝ) with hi|hi
    · have an : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have small := short_scale (by positivity : (0:ℝ)<k) ht hH an h hi
      exact le_trans (near n k _ q hk hn (by omega) R small)
        (le_add_of_nonneg_right (mul_nonneg c0 w0))
    · apply le_trans _ (le_add_of_nonneg_left (by unfold B; positivity))
      apply mul_le_mul_of_nonneg_left _ c0
      have bw := pow_le_pow_left₀ (p_nonneg _) (far hk (by linarith) et hi) q
      rw [← exp_nat_mul, mul_neg] at bw
      exact bw
  have s := sum_le_sum (s := range k) (fun i _ => each i)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0), ← sum_mul] at s
  have cf : (∑ i ∈ range k, coeff n k (i+1)) ≤ (n.choose k : ℝ) := by
    rw [← total_coeff n k hn, sum_range_succ']
    apply le_add_of_nonneg_right
    unfold coeff; positivity
  have raw_eq : raw n k q = ∑ i ∈ range k, coeff n k (i+1) * p (i+1)^q := by
    rw [raw,meanSize,sum_range_succ']
    have p0 : p 0 = 1 := by simp [p,Nat.centralBinom_eq_two_mul_choose]
    simp [p0,coeff]
  rw [raw_eq]
  exact s.trans (add_le_add (le_refl B) (mul_le_mul_of_nonneg_right cf (exp_pos _).le))

end
end QGT.Design

namespace QGT.Design
open Finset Real Filter Topology
open QGT.Rate
noncomputable section

theorem popLogs (F : Family) (i : ℕ) (ht : 1 ≤ log (F.k i : ℝ)) :
    (F.k i : ℝ) * log 2 ≤ H F i ∧
    (F.k i : ℝ) * log (F.n i : ℝ) ≤ (2 / log 2 + 1) * log (F.k i : ℝ) * H F i := by
  have hk := F.positive i
  have hn := F.half i
  have np : 0 < F.n i := by omega
  obtain ⟨h,nh,ph,hh⟩ := populationBound hk hn
  have ln2 : 0 < log 2 := log_pos one_lt_two
  have q1 : (F.k i : ℝ) * ((h:ℝ)-1) * log 2 ≤ H F i := by
    have z : (2:ℝ)^(F.k i*(h-1)) ≤ N F i := by unfold N; exact_mod_cast ph
    have b := log_le_log (by positivity) z
    rw [log_pow, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at b
    exact b
  have q2 : log (F.n i : ℝ) ≤ log (F.k i : ℝ) + (h:ℝ)*log 2 := by
    have z : (F.n i : ℝ) ≤ F.k i * (2:ℝ)^h := by exact_mod_cast nh
    have b := log_le_log (by positivity) z
    rw [log_mul (by positivity) (by positivity),log_pow] at b
    exact b
  have lnsmall : log 2 ≤ (1 : ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have kp : (0:ℝ) ≤ F.k i := by positivity
  have low : (F.k i : ℝ)*log 2 ≤ H F i := by
    linarith only [q1,mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg kp ln2.le)]
  have ka : (F.k i : ℝ) ≤ H F i / log 2 := (le_div_iff₀ ln2).mpr low
  refine ⟨low, ?_⟩
  have p := Hpos F i
  have f : 2 / log 2 * log (F.k i : ℝ) * H F i =
      2 * log (F.k i : ℝ) * (H F i / log 2) := by ring
  linarith only [q1, mul_le_mul_of_nonneg_left q2 kp, f,
    mul_le_mul_of_nonneg_left (lnsmall.trans ht) kp,
    mul_le_mul_of_nonneg_left ka (show 0 ≤ log (F.k i : ℝ) by linarith),
    mul_le_mul_of_nonneg_right ht p.le]

def ell (F : Family) (i : ℕ) := log (F.k i : ℝ)

theorem ell_grows (F : Family) : Tendsto (ell F) atTop atTop := by
  have g : Tendsto F.k atTop atTop := tendsto_atTop.2 fun K => eventually_atTop.2 (F.grows K)
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp g)

theorem H_grows (F : Family) : Tendsto (H F) atTop atTop := by
  have g : Tendsto F.k atTop atTop := tendsto_atTop.2 fun K => eventually_atTop.2 (F.grows K)
  have u : Tendsto (fun i => (F.k i : ℝ)*log 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp g).atTop_mul_const (log_pos one_lt_two)
  exact tendsto_atTop_mono' atTop (((ell_grows F).eventually (eventually_ge_atTop 1)).mono
    (fun i hi => (popLogs F i hi).1)) u

def shortCost (F : Family) (i : ℕ) := C / (ell F i)^2
def longCost (F : Family) (i : ℕ) :=
  1 - budgetRate F i * ((1 - 3 * (log (ell F i) / ell F i))/2) - listRate F i

def errorRate (F : Family) (i : ℕ) :=
  -(max (longCost F i) (max (shortCost F i) 0) + log 3 / H F i)

theorem boundPos (n k q L : ℕ) (hl : 0 < L) : 0 < bound n k q L := by
  have ll : (0:ℝ) < L := by positivity
  exact div_pos ll (by linarith [mean_ge_one n k q] : (0:ℝ) < L + meanSize n k q - 1)

theorem penalty_eq (F : Family) (i : ℕ) (ht : 1 ≤ ell F i) :
    H F i * longCost F i =
      H F i - F.q i * penalty (ell F i) - log (F.L i : ℝ) := by
  have hp := (Hpos F i).ne'
  have tp : ell F i ≠ 0 := by linarith
  unfold longCost budgetRate listRate penalty
  change H F i * (1 - ((F.q i:ℝ)*ell F i / H F i) *
    ((1 - 3*(log (ell F i) / ell F i))/2) - log ↑(F.L i) / H F i) = _
  field_simp

theorem N_choose (F : Family) (i : ℕ) : N F i = (F.n i).choose (F.k i) :=
  binom_choose _ _

theorem raw_upper (F : Family) (i : ℕ) (ht : 1 ≤ ell F i) :
    raw (F.n i) (F.k i) (F.q i) ≤
      exp (H F i * shortCost F i - F.q i * log 2) +
        (F.L i : ℝ) * exp (H F i * longCost F i) := by
  have kp := F.positive i
  have hn := F.half i
  have lp := F.nonempty i
  have np : 0 < N F i := lt_of_lt_of_le (by decide : 0 < 2) (Nlarge F i)
  apply (raw_estimate (F.n i) (F.k i) (F.q i) kp (by omega) _ _ ht rfl
    (Hpos F i) (popLogs F i ht).2).trans_eq
  rw [penalty_eq F i ht, exp_sub (H F i - ↑(F.q i)*penalty (ell F i)),exp_log (by positivity : (0:ℝ) < F.L i), mul_div_cancel₀ _ (by positivity : (F.L i:ℝ) ≠ 0)]
  rw [shortCost, mul_comm (H F i), sub_eq_add_neg (H F i), exp_add, ← N_choose,
     show exp (H F i) = (N F i : ℝ) from exp_log (by positivity)]

theorem rateLower (F : Family) (i : ℕ) (ht : 1 ≤ ell F i) {P : ℝ}
    (hb : bound (F.n i) (F.k i) (F.q i) (F.L i) ≤ P) :
    errorRate F i ≤ log P / H F i := by
  let R := max (longCost F i) (max (shortCost F i) 0)
  let a := exp (H F i * R)
  let L : ℝ := F.L i
  have hl := F.nonempty i
  have l1 : 1 ≤ L := by unfold L; exact_mod_cast (show 1 ≤ F.L i from hl)
  have lp : 0 < L := by linarith
  have h := Hpos F i
  have nn : 0 ≤ R := le_max_of_le_right (le_max_right _ _)
  have a1 : 1 ≤ a := Real.one_le_exp_iff.mpr (mul_nonneg h.le nn)
  have la : a ≤ L*a := le_mul_of_one_le_left (by linarith) l1
  have r1 : exp (H F i * shortCost F i - F.q i * log 2) ≤ a := by
    apply exp_le_exp.mpr
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (log_pos one_lt_two).le)).trans
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) h.le)
  have r2 : exp (H F i * longCost F i) ≤ a :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) h.le)
  have b : L + meanSize (F.n i) (F.k i) (F.q i) - 1 ≤ 3*a*L := by
    have s := raw_upper F i ht
    unfold raw at s
    change _ ≤ _ + L * _ at s
    linarith only [s, r1, mul_le_mul_of_nonneg_left r2 lp.le,la, le_mul_of_one_le_right lp.le a1]
  have inv : 1/(3*a) ≤ P := by
    apply le_trans _ hb
    unfold bound
    have d : (0:ℝ) < L + meanSize (F.n i) (F.k i) (F.q i) - 1 := by
      linarith [mean_ge_one (F.n i) (F.k i) (F.q i)]
    apply (div_le_div_iff₀ (by linarith : 0 < 3*a) d).mpr
    change 1 * _ ≤ L * (3*a)
    rw [one_mul,mul_comm L]
    exact b
  have lg := log_le_log (by positivity) inv
  rw [log_div one_ne_zero (by positivity), log_one,
    log_mul (by norm_num) (by positivity), show log a = H F i * R from log_exp _] at lg
  rw [le_div_iff₀ h]
  change -(R + log 3 / H F i) * H F i ≤ _
  rw [neg_mul,add_mul,div_mul_cancel₀ _ h.ne']
  linarith only [lg]

theorem costLimits (F : Family) {c v : ℝ} (hc : Tendsto (budgetRate F) atTop (𝓝 c))
    (hv : Tendsto (listRate F) atTop (𝓝 v)) :
    Tendsto (longCost F) atTop (𝓝 (1-c/2-v)) ∧
    Tendsto (errorRate F) atTop (𝓝 (-max (1-c/2-v) 0)) := by
  have g := ell_grows F
  have r : Tendsto (fun i => log (ell F i) / ell F i) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp g
  have u : Tendsto (longCost F) atTop (𝓝 (1-c/2-v)) := by
    have a := (tendsto_const_nhds (x := (1:ℝ))).sub
      (hc.mul (((tendsto_const_nhds (x := (1:ℝ))).sub (r.const_mul 3)).div_const 2))
    unfold longCost
    simpa only [ mul_zero, sub_zero, mul_one_div] using a.sub hv
  have s : Tendsto (shortCost F) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp g)
  have w : Tendsto (fun i => log 3 / H F i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (H_grows F)
  refine ⟨u,?_⟩
  unfold errorRate
  simpa only [max_self,add_zero] using
    ((u.max (s.max (tendsto_const_nhds (x := (0:ℝ))))).add w).neg

/- Embed a fixed matrix and its decoder in the same decision-tree model
   as the discrete converse. A query uses only the length of the past. -/
variable {n k q L : ℕ}

def wordOf (s : Finset (Fin n)) : Word := List.ofFn fun i : Fin n => decide (i ∈ s)

theorem wordBit (s : Finset (Fin n)) (i : Fin n) :
    mark (wordOf s) i = decide (i ∈ s) := by
  simp [mark,wordOf,i.isLt]

theorem wordInj : Function.Injective (@wordOf n) := by
  intro s t h
  ext i
  have b := congrArg (fun w => mark w i) h
  change mark (wordOf s) i = mark (wordOf t) i at b
  rw [wordBit,wordBit] at b
  simpa using b

theorem dotSum (f g : Vec) (m : ℕ) : dot m f g = ∑ i ∈ range m, f i * g i := by
  induction m with
  | zero => simp [dot]
  | succ m ih => rw [dot, ih, sum_range_succ]

theorem wordWt (s : Finset (Fin n)) : wt n (wordOf s) = s.card := by
  rw [wt, dotSum, ← Fin.sum_univ_eq_sum_range]
  simp [bits,wordBit,one]

theorem readWord (s r : Finset (Fin n)) :
    dot n (bits (mark (wordOf s))) (bits (mark (wordOf r))) = readRow r s := by
  rw [dotSum, ← Fin.sum_univ_eq_sum_range]
  have eq : (univ : Finset (Fin n)).filter (fun i => i ∈ r ∩ s) = r ∩ s := by ext; simp
  calc
    _ = ∑ i : Fin n, if i ∈ r ∩ s then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro i _
      unfold bits
      rw [wordBit,wordBit]
      by_cases hr : i ∈ r <;> by_cases hs : i ∈ s <;> simp [hr,hs]
    _ = _ := by rw [sum_boole,eq,Nat.cast_id]; rfl

def rowAsk (A : MatrixRows (Fin n) q) : Ask :=
  fun past => if h : past.length < q then mark (wordOf (A ⟨past.length,h⟩)) else fun _ => false

def observation (q : ℕ) (ys : List ℕ) (i : Fin q) := ys[i.val]?.getD 0

theorem rowRead (A : MatrixRows (Fin n) q) (s : Finset (Fin n)) (m : ℕ)
    (past : List ℕ) (i : ℕ) (hm : i < m) (hq : past.length+i < q) :
    (transcript n (rowAsk A) (bits (mark (wordOf s))) m past)[i]? =
      some (readRow (A ⟨past.length+i,hq⟩) s) := by
  induction m generalizing past i with
  | zero => omega
  | succ m ih =>
    rw [transcript]
    cases i with
    | zero =>
      have pl : past.length < q := by omega
      simp only [List.getElem?_cons_zero, rowAsk, dite_eq_left pl, readWord,Nat.add_zero]
    | succ i =>
      rw [List.getElem?_cons_succ]
      rw [ih _ i (by omega) (by simp only [List.length_cons]; omega)]
      have ef : ∀ (h : (dot n (bits (mark (wordOf s))) (bits (rowAsk A past)) :: past).length + i < q),
          (⟨(dot n (bits (mark (wordOf s))) (bits (rowAsk A past)) :: past).length + i,h⟩ : Fin q) =
            ⟨past.length + (i+1),hq⟩ := by
        intro h
        apply Fin.ext
        simp only [List.length_cons]
        omega
      rw [ef]

theorem observation_eq (A : MatrixRows (Fin n) q) (s : Finset (Fin n)) :
    observation q (transcript n (rowAsk A) (bits (mark (wordOf s))) q []) = answers A s := by
  funext i
  unfold observation
  rw [rowRead A s q [] i i.isLt (by simp)]
  simp [answers]

def staticStrategy (A : MatrixRows (Fin n) q)
    (dec : (Fin q → ℕ) → Finset (Finset (Fin n))) (hl : ∀ z, (dec z).card ≤ L) :
    Strategy L where
  ask := rowAsk A
  out ys := (dec (observation q ys)).toList.map wordOf
  bound ys := by simpa using hl (observation q ys)

def recovered (A : MatrixRows (Fin n) q) (k : ℕ)
    (dec : (Fin q → ℕ) → Finset (Finset (Fin n))) :=
  (QGT.Design.layer (Fin n) k).filter (fun x => x ∈ dec (answers A x))

theorem hitMember {X : Type} [DecidableEq X] (m q' : ℕ) (f : X → ℕ → Bool)
    (pop : List X) (ask : Ask) (out : List ℕ → List X) (x : X)
    (ha : x ∈ pop) (hb : x ∈ out (transcript m ask (bits (f x)) q' [])) :
    x ∈ hits m q' f pop ask out :=
  List.mem_filter.mpr ⟨ha,List.contains_iff_mem.mpr hb⟩

theorem realized (A : MatrixRows (Fin n) q)
    (dec : (Fin q → ℕ) → Finset (Finset (Fin n))) (hl : ∀ z, (dec z).card ≤ L) (k : ℕ) :
    (recovered A k dec).card ≤ best n k q L := by
  let S := staticStrategy A dec hl
  apply le_trans _ (leBest n k q S)
  unfold QGT.Rate.count
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card_of_injOn wordOf _ wordInj.injOn
  intro s hs
  obtain ⟨hx,hit⟩ := mem_filter.mp hs
  apply List.mem_toFinset.mpr
  apply hitMember
  · apply (fullLayer _ _ _).mpr
    exact ⟨by simp [wordOf],(wordWt s).trans (mem_powersetCard.mp hx).2⟩
  · change wordOf s ∈ (dec (observation q
      (transcript n (rowAsk A) (bits (mark (wordOf s))) q []))).toList.map wordOf
    rw [observation_eq]
    exact List.mem_map.mpr ⟨s,mem_toList.mpr hit,rfl⟩

def lower (F : Family) (i : ℕ) := bound (F.n i) (F.k i) (F.q i) (F.L i)

def achieves (F : Family) (P : ℕ → ℝ) :=
  ∀ i, ∃ (A : MatrixRows (Fin (F.n i)) (F.q i))
    (dec : (Fin (F.q i) → ℕ) → Finset (Finset (Fin (F.n i)))),
    (∀ z, dec z ⊆ consistent A (F.k i) z ∧ (dec z).card ≤ F.L i) ∧
    P i = ((recovered A (F.k i) dec).card : ℝ) / (N F i : ℝ)

theorem fixed_upper (F : Family) {P : ℕ → ℝ} (hp : achieves F P) (i : ℕ) :
    P i ≤ prob F i := by
  obtain ⟨A,dec,hd,eq⟩ := hp i
  rw [eq, prob]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold optimum
  exact_mod_cast realized A dec (fun z => (hd z).2) (F.k i)

theorem fixed_exists (F : Family) : ∃ P, achieves F P ∧ ∀ i, lower F i ≤ P i := by
  have ex (i : ℕ) := finiteAchievability (F.n i) (F.k i) (F.q i) (F.L i)
      (by have := F.half i; omega) (F.nonempty i)
  choose A dec hd using ex
  refine ⟨fun i => ((recovered (A i) (F.k i) (dec i)).card : ℝ) / (N F i : ℝ),
    fun i => ⟨A i,dec i,(hd i).1,rfl⟩,fun i => ?_⟩
  change lower F i ≤ ((recovered (A i) (F.k i) (dec i)).card : ℝ) / (N F i : ℝ)
  rw [N_choose]
  exact (hd i).2

theorem sandwich_limit (F : Family) {c v : ℝ}
    (hc : Tendsto (budgetRate F) atTop (𝓝 c))
    (hv : Tendsto (listRate F) atTop (𝓝 v))
    (P : ℕ → ℝ) (lo : ∀ i, lower F i ≤ P i) (up : ∀ i, P i ≤ prob F i) :
    Tendsto (fun i => log (P i) / H F i) atTop (𝓝 (-max (1-c/2-v) 0)) := by
  have cov := isCoboundedUnder_le_of_le (atTop : Filter ℕ) (fun i => (rate_range F i).1)
  have bd := isBoundedUnder_of_eventually_le
    (Filter.Eventually.of_forall fun i => (rate_range F i).2 : ∀ᶠ i in atTop, rate F i ≤ 0)
  have u := (limsup_le_iff cov bd).mp (realLimsup F hc hv)
  apply tendsto_order.2
  constructor
  · intro y hy
    have a := (costLimits F hc hv).2.eventually (lt_mem_nhds hy)
    have b := (ell_grows F).eventually (eventually_ge_atTop 1)
    exact (a.and b).mono fun i hi => lt_of_lt_of_le hi.1 (rateLower F i hi.2 (lo i))
  · intro y hy
    apply (u y hy).mono
    intro i hi
    have pp := (boundPos _ _ _ _ (F.nonempty i) : 0 < lower F i).trans_le (lo i)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log pp (up i)) (Hpos F i).le) hi

/-- The uniform-average exponent, with base-two logarithms. It is both the
    adaptive optimum's limit and the limit of a sequence of fixed designs. -/
theorem sharpExponent (F : Family) {c v : ℝ}
    (hc : Tendsto (fun i => F.q i * bitsLog (F.k i) / entropyBits F i) atTop (𝓝 c))
    (hv : Tendsto (fun i => bitsLog (F.L i) / entropyBits F i) atTop (𝓝 v)) :
    Tendsto (fun i => bitsLog (prob F i) / entropyBits F i) atTop
      (𝓝 (-max (1-c/2-v) 0)) ∧
    ∃ P, achieves F P ∧ Tendsto (fun i => bitsLog (P i) / entropyBits F i) atTop
      (𝓝 (-max (1-c/2-v) 0)) := by
  simp only [logRatio, logRatioOne] at hc hv ⊢
  obtain ⟨P,hp,hb⟩ := fixed_exists F
  have h := fixed_upper F hp
  exact ⟨sandwich_limit F hc hv (prob F) (fun i => (hb i).trans (h i)) (fun _ => le_rfl),
    P,hp,sandwich_limit F hc hv P hb h⟩

/- A zero exponent need not imply high success. In the strict regime
   we separately bound the mean number of competitors divided by L. -/
def scale (F : Family) (i : ℕ) := H F i / ell F i

theorem scale_grows (F : Family) : Tendsto (scale F) atTop atTop := by
  have g : Tendsto F.k atTop atTop := tendsto_atTop.2 fun K => eventually_atTop.2 (F.grows K)
  have t : Tendsto (fun i => (ell F i)^2 / (F.k i:ℝ)) atTop (𝓝 0) := by
    simpa only [ell,Function.comp_def, one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.comp g)
  apply tendsto_atTop_mono' atTop _ (ell_grows F)
  have u := t.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2)))
  apply (u.and ((ell_grows F).eventually (eventually_ge_atTop 1))).mono
  intro i hi
  have h := hi.2
  have kp := F.positive i
  have b := (div_lt_iff₀ (by positivity : (0:ℝ) < F.k i)).mp hi.1
  unfold scale
  rw [le_div_iff₀ (by linarith : 0 < ell F i), ← sq]
  rw [mul_comm (log 2)] at b
  exact b.le.trans (popLogs F i h).1

def nearCost (F : Family) (i : ℕ) :=
  C / ell F i - budgetRate F i * log 2 - listRate F i

theorem relative_upper (F : Family) (i : ℕ) (ht : 1 ≤ ell F i) :
    raw (F.n i) (F.k i) (F.q i) / (F.L i : ℝ) ≤
    exp (scale F i * nearCost F i) + exp (H F i * longCost F i) := by
  have lp := F.nonempty i
  have hp := Hpos F i
  have tp : 0 < ell F i := by linarith
  have hl : 0 ≤ log (F.L i:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ F.L i from lp))
  apply le_trans (div_le_div_of_nonneg_right (raw_upper F i ht) (Nat.cast_nonneg _))
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (F.L i:ℝ) ≠ 0)]
  refine add_le_add ?_ le_rfl
  conv_lhs => rhs; rw [← exp_log (by positivity : (0:ℝ) < F.L i)]
  rw [← exp_sub,exp_le_exp]
  have e : scale F i * nearCost F i =
      H F i * shortCost F i - F.q i * log 2 - log (F.L i : ℝ)/ell F i := by
    unfold scale nearCost budgetRate listRate shortCost
    change H F i / ell F i * (C / ell F i -
      ((F.q i:ℝ)*ell F i / H F i)*log 2 - log ↑(F.L i)/H F i) = _
    field_simp
  rw [e]
  exact sub_le_sub_left (div_le_self hl ht) _

theorem lower_reliable (F : Family) {c v : ℝ} (hc : Tendsto (budgetRate F) atTop (𝓝 c))
    (hv : Tendsto (listRate F) atTop (𝓝 v)) (hs : 1 < c/2 + v) :
    Tendsto (lower F) atTop (𝓝 1) := by
  have cn : 0 ≤ c := ge_of_tendsto hc (Filter.Eventually.of_forall fun i =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by exact_mod_cast (show 1 ≤ F.k i from F.positive i)))) (Hpos F i).le)
  have vn : 0 ≤ v := ge_of_tendsto hv (Filter.Eventually.of_forall fun i =>
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ F.L i from F.nonempty i))) (Hpos F i).le)
  have neg : 0 - c*log 2 - v < 0 := by
    rcases cn.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
      linarith
    · linarith [mul_pos hz (log_pos (by norm_num : (1:ℝ)<2))]
  have u : Tendsto (fun i => C / ell F i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ell_grows F)
  have nc : Tendsto (nearCost F) atTop (𝓝 (0 - c*log 2 - v)) :=
    (u.sub (hc.mul_const (log 2))).sub hv
  have small := tendsto_exp_atBot.comp ((scale_grows F).atTop_mul_neg neg nc)
  have large := tendsto_exp_atBot.comp ((H_grows F).atTop_mul_neg
    (by linarith : 1 - c/2 - v < 0) (costLimits F hc hv).1)
  let E := fun i => raw (F.n i) (F.k i) (F.q i) / (F.L i : ℝ)
  have conv : Tendsto E atTop (𝓝 0) := by
    have upper : Tendsto (fun i => exp (scale F i * nearCost F i) +
        exp (H F i * longCost F i)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_add] using small.add large
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · exact Filter.Eventually.of_forall fun i => div_nonneg
        (sub_nonneg.mpr (mean_ge_one _ _ _)) (Nat.cast_nonneg _)
    · exact ((ell_grows F).eventually (eventually_ge_atTop 1)).mono (relative_upper F)
  have id : lower F = fun i => 1 / (1 + E i) := by
    funext i
    have lp := F.nonempty i
    have l : (F.L i:ℝ) ≠ 0 := by positivity
    unfold lower bound E raw
    rw [show (1:ℝ) + (meanSize (F.n i) (F.k i) (F.q i) - 1) / F.L i =
        ((F.L i:ℝ) + meanSize (F.n i) (F.k i) (F.q i) - 1) / F.L i by
          rw [add_sub_assoc,add_div,div_self l],
        div_div_eq_mul_div,one_mul]
  rw [id]
  simpa only [add_zero,div_one] using!
    ((tendsto_const_nhds (x := (1:ℝ))).div (conv.const_add 1) (by norm_num))

theorem reliable (F : Family) {c v : ℝ}
    (hc : Tendsto (fun i => F.q i * bitsLog (F.k i) / entropyBits F i) atTop (𝓝 c))
    (hv : Tendsto (fun i => bitsLog (F.L i) / entropyBits F i) atTop (𝓝 v))
    (hs : 1 < c/2 + v) :
    Tendsto (prob F) atTop (𝓝 1) ∧ ∃ P, achieves F P ∧ Tendsto P atTop (𝓝 1) := by
  simp only [logRatio, logRatioOne] at hc hv
  obtain ⟨P,hp,hb⟩ := fixed_exists F
  have h := fixed_upper F hp
  have up (i : ℕ) : prob F i ≤ 1 := by
    have n : 0 < N F i := lt_of_lt_of_le (by decide : 0 < 2) (Nlarge F i)
    rw [prob, div_le_iff₀ (by positivity : (0:ℝ) < N F i),one_mul]
    exact_mod_cast (show optimum F i ≤ N F i from bestLE _ _ _ _)
  have pconv : Tendsto P atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (lower_reliable F hc hv hs) tendsto_const_nhds hb (fun i => (h i).trans (up i))
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le pconv tendsto_const_nhds h up, P,hp,pconv⟩

end
end QGT.Design

#print axioms QGT.feedbackConverse
#print axioms QGT.factorTwo
#print axioms QGT.Rate.uniformCount
#print axioms QGT.Rate.rationalBound
#print axioms QGT.Rate.adaptiveLimsup
#print axioms QGT.Rate.randomizedLimsup
#print axioms QGT.Rate.belowTwo
#print axioms QGT.Rate.exchangeMono
#print axioms QGT.Rate.uniformBlock
#print axioms QGT.Rate.adaptiveStrongConverse
#print axioms QGT.Design.shell
#print axioms QGT.Design.rowCount
#print axioms QGT.Design.equalRows
#print axioms QGT.Design.meanIdentity
#print axioms QGT.Design.share_sum
#print axioms QGT.Design.decode_exists
#print axioms QGT.Design.finiteAchievability
#print axioms QGT.Design.square_p
#print axioms QGT.Design.raw_estimate
#print axioms QGT.Design.rateLower
#print axioms QGT.Design.realized
#print axioms QGT.Design.sharpExponent
#print axioms QGT.Design.reliable
