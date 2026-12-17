import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Finset Real MeasureTheory
open scoped Interval
namespace QGT.Gauss
noncomputable section
set_option maxHeartbeats 1400000
variable {a b : ℝ}
def cost (b : ℝ) := log (√(π / b)) + b/12

theorem unitCell (z b : ℝ) :
    exp (-b*(z^2+1/12)) ≤ ∫ x in z-1/2..z+1/2, exp (-b*x^2) := by
  let u := -b*(z^2+1/12)
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (a := z-1/2) (b := z+1/2) (f := fun x => exp u * ((-b)*x^2 - (u-1)))
    (g := fun x => exp (-b*x^2)) (by linarith)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by
      intro x _
      calc
        _ = exp u * ((-b*x^2-u)+1) := by ring
        _ ≤ exp u * exp (-b*x^2-u) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add];congr 1;ring)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul] at h
  change exp u ≤ _
  apply le_trans _ h
  dsimp [u]
  norm_num
  exact le_of_eq (by ring)

theorem normalizer (hb : 0 < b) (p : ℝ) (N : ℕ) :
    ∑ j ∈ range N, exp (-cost b - b*((j:ℝ)-p)^2) ≤ 1 := by
  let t := fun j : ℕ => (j:ℝ)-p-1/2
  have r : 0 < √(π/b) := by positivity
  apply le_of_mul_le_mul_left _ r
  rw [mul_one,mul_sum]
  have hi := integrable_exp_neg_mul_sq hb
  calc
    _ ≤ ∑ j ∈ range N, ∫ x in t j..t (j+1), exp (-b*x^2) := by
      apply sum_le_sum
      intro j _
      rw [show t (j+1) = (j:ℝ)-p+1/2 by simp only [t,Nat.cast_add,Nat.cast_one];ring]
      apply le_trans _ (unitCell ((j:ℝ)-p) b)
      rw [← exp_log r,← exp_add]
      apply le_of_eq
      congr 1
      unfold cost
      ring
    _ = ∫ x in t 0..t N, exp (-b*x^2) :=
      intervalIntegral.sum_integral_adjacent_intervals (a := t)
        (fun _ _ => hi.intervalIntegrable)
    _ ≤ ∫ x : ℝ, exp (-b*x^2) := by
      rw [intervalIntegral.integral_of_le (by simp [t])]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := integral_gaussian _

theorem tangent (M u : ℝ) (hm : 0 < M) (hu : 0 ≤ u) (z : ℝ) :
    u * log M - u * log u ≤ u*z + M*exp (-z) - u := by
  rcases hu.eq_or_lt with e|e
  · rw [← e];simp;positivity
  have h := log_le_sub_one_of_pos (show 0 < M*exp (-z)/u by positivity)
  rw [log_div (by positivity) e.ne', log_mul hm.ne' (exp_pos _).ne',log_exp] at h
  have hh := mul_le_mul_of_nonneg_right h e.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at hh
  linarith

theorem rowEntropy {N : ℕ} (hb : 0 < b) (p : ℝ) (u : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ u j) (M : ℝ) (hm : 0 < M) (he : ∑ j ∈ range N, u j = M) :
    M * log M ≤ (∑ j ∈ range N, u j * log (u j)) + M * cost b +
      b * ∑ j ∈ range N, u j * ((j:ℝ)-p)^2 := by
  have g := sum_le_sum (s := range N) (fun j _ => tangent M (u j) hm (hn j)
    (cost b + b*((j:ℝ)-p)^2))
  simp_rw [neg_add, ← sub_eq_add_neg, mul_add, ← mul_assoc, mul_comm (u _) b,
    mul_assoc b] at g
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,
    ← sum_mul, ← mul_sum, ← mul_sum,he] at g
  have t := mul_le_mul_of_nonneg_left (normalizer hb p N) hm.le
  linarith

def slope (x : ℝ) := log x - log (1-x) - 4*x
theorem slopeMono : MonotoneOn slope (Set.Ioo 0 1) := by
  have hh (x : ℝ) (h : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt slope (1/x+1/(1-x)-4) x := by
    have l := h.1.ne'
    have r : 1-x ≠ 0 := by linarith [h.2]
    have d := ((hasDerivAt_log l).sub (((hasDerivAt_id' x).const_sub 1).log r)).sub
      ((hasDerivAt_id' x).const_mul 4)
    convert d using 1 <;> try rfl
    simp only [div_eq_mul_inv]; ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
  · exact fun x h => (hh x h).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq];exact fun x h => (hh x h).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro x h
  rw [(hh x h).deriv]
  have l := h.1
  have r := sub_pos.mpr h.2
  field_simp
  nlinarith [sq_nonneg (2*x-1)]

def gap (b x : ℝ) :=
  x*log x - x*log b + ((1-x)*log (1-x)-(1-x)*log (1-b)) - 2*(x-b)^2

theorem gapD (b x : ℝ) (h : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (gap b) (slope x - slope b) x := by
  have l := h.1.ne'
  have r : 1-x ≠ 0 := by linarith [h.2]
  have i := hasDerivAt_id' x
  have j := i.const_sub (1:ℝ)
  have d := ((((i.mul (hasDerivAt_log l)).sub (i.mul_const (log b)))).add
    ((j.mul (j.log r)).sub (j.mul_const (log (1-b))))).sub
      (((i.sub_const b).pow 2).const_mul 2)
  convert d using 1 <;> try rfl
  dsimp [slope]
  field_simp
  ring

theorem pinsker (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b < 1) :
    2*(a-b)^2 ≤ a*(log a-log b)+(1-a)*(log (1-a)-log (1-b)) := by
  have hc : Continuous (gap b) := by
    unfold gap
    have t : Continuous (fun x : ℝ => (1-x)*log (1-x)) :=
      continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      (t.sub ((continuous_const.sub continuous_id).mul continuous_const))).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have h : gap b b ≤ gap b a := by
    rcases le_total a b with e|e
    · have g : AntitoneOn (gap b) (Set.Icc 0 b) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => slope x - slope b)
          (convex_Icc _ _) hc.continuousOn
        · rw [interior_Icc];intro x hx
          exact (gapD b x ⟨hx.1,hx.2.trans hb'⟩).hasDerivWithinAt
        rw [interior_Icc];intro x hx
        exact sub_nonpos.mpr (slopeMono ⟨hx.1,hx.2.trans hb'⟩ ⟨hb,hb'⟩ hx.2.le)
      exact g ⟨ha,e⟩ ⟨hb.le,le_rfl⟩ e
    · have g : MonotoneOn (gap b) (Set.Icc b 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => slope x - slope b)
          (convex_Icc _ _) hc.continuousOn
        · rw [interior_Icc];intro x hx
          exact (gapD b x ⟨hb.trans hx.1,hx.2⟩).hasDerivWithinAt
        rw [interior_Icc];intro x hx
        exact sub_nonneg.mpr (slopeMono ⟨hb,hb'⟩ ⟨hb.trans hx.1,hx.2⟩ hx.1.le)
      exact g ⟨le_rfl,hb'.le⟩ ⟨e,ha'⟩ e
  unfold gap at h
  linarith

variable {n k q : ℕ}
abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Pop (n : ℕ) := Finset (Row n)
abbrev Ask (n : ℕ) := List ℕ → Row n
def run (A : Ask n) (x : Row n) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | q+1, h =>
    let a := (A h ∩ x).card
    a :: run A x q (a::h)
def cell (T : Pop n) (S : Row n) (j : ℕ) := T.filter fun x => (S ∩ x).card = j
def size (T : Pop n) : ℝ := T.card
theorem split (T : Pop n) (S : Row n) (f : Row n → ℝ) :
    ∑ j ∈ range (n+1), ∑ x ∈ cell T S j, f x = ∑ x ∈ T, f x := by
  refine sum_fiberwise_of_maps_to (g := fun x => (S ∩ x).card) ?_ f
  intro x _
  exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ (S ∩ x)))
theorem splitSize (T : Pop n) (S : Row n) :
    ∑ j ∈ range (n+1), size (cell T S j) = size T := by
  simpa [size] using split T S (fun _ => 1)
structure Ledger (n : ℕ) (σ : Type) where
  valid : Pop n → σ → Prop
  W : Pop n → σ → ℝ
  pred : Pop n → σ → Row n → ℝ
  next : Pop n → σ → Row n → ℕ → σ
  nn : ∀ T s, valid T s → 0 ≤ W T s
  preserve : ∀ T s S j, valid T s → (cell T S j).Nonempty →
    valid (cell T S j) (next T s S j)
  empty : ∀ s, W ∅ s = 0
  step : ∀ T s S, valid T s → T.Nonempty →
    (∑ j ∈ range (n+1), W (cell T S j) (next T s S j)) +
    (∑ j ∈ range (n+1), size (cell T S j) * ((j:ℝ)-pred T s S)^2) ≤ W T s

theorem chain {σ : Type} (D : Ledger n σ) (A : Ask n) (hb : 0 < b)
    (q : ℕ) (h : List ℕ) (T : Pop n) (s : σ) (hv : D.valid T s)
    (inj : Set.InjOn (fun x => run A x q h) ↑T) :
    size T * log (size T) ≤ size T * q * cost b + b * D.W T s := by
  induction q generalizing h T s with
  | zero =>
    have r : T.card ≤ 1 := card_le_one.mpr (fun x hx y hy => inj hx hy rfl)
    have m := D.nn T s hv
    have v := mul_nonneg hb.le m
    rcases (show T.card = 0 ∨ T.card = 1 by omega) with e|e <;> simp [size,e,v]
  | succ q ih =>
    rcases T.eq_empty_or_nonempty with e|ht
    · rw [e];simp [size,D.empty]
    let S := A h
    let U := cell T S
    let t := D.next T s S
    have sub (j : ℕ) : size (U j)*log (size (U j)) ≤
        size (U j)*q*cost b + b*D.W (U j) (t j) := by
      rcases (U j).eq_empty_or_nonempty with e|ne
      · rw [e];simp [size,D.empty]
      apply ih (j::h) _ _ (D.preserve T s S j hv ne)
      intro x hx y hy he
      obtain ⟨ax,bx⟩ := mem_filter.mp (show x ∈ cell T S j from hx)
      obtain ⟨ay,byy⟩ := mem_filter.mp (show y ∈ cell T S j from hy)
      apply inj ax ay
      change run A x (q+1) h = run A y (q+1) h
      unfold S at bx byy
      dsimp only at he
      rw [run,run,bx,byy,he]
    have suball := sum_le_sum (s := range (n+1)) (fun j _ => sub j)
    rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,show ∑ j ∈ range (n+1),size (U j) =
      size T from splitSize T S] at suball
    have m : 0 < size T := by unfold size; exact_mod_cast card_pos.mpr ht
    have c := rowEntropy hb (D.pred T s S) (fun j => size (U j))
      (fun j => Nat.cast_nonneg _) (size T) m (splitSize T S)
    have z := mul_le_mul_of_nonneg_left (D.step T s S hv ht) hb.le
    push_cast
    dsimp [t,U] at suball c
    linarith

def B (q : ℕ) (R : ℝ) := (q:ℝ)/2 * log (2*π*exp 1*(R/q+1/12))
theorem optimize {σ : Type} (D : Ledger n σ) (A : Ask n) (hq : 0 < q)
    (T : Pop n) (s : σ) (hv : D.valid T s)
    (inj : Set.InjOn (fun x => run A x q []) ↑T)
    {R : ℝ} (hr : 0 ≤ R) (hi : D.W T s ≤ size T * R) :
    (T.card:ℝ) ≤ exp (B q R) := by
  rcases T.eq_empty_or_nonempty with e|ht
  · rw [e,card_empty,Nat.cast_zero]; exact (exp_pos _).le
  have m : 0 < size T := by unfold size; exact_mod_cast card_pos.mpr ht
  apply (log_le_iff_le_exp m).mp
  let v := R/q+1/12
  have vp : 0 < v := by unfold v; positivity
  let t := 1/(2*v)
  have tp : 0 < t := by unfold t; positivity
  have c := chain D A tp q [] T s hv inj
  have z : (q:ℝ)*cost t + t*R = B q R := by
    have e : 2*π*exp 1*(R/q+1/12) = π/t * exp 1 := by
      change 2*π*exp 1*v = _
      unfold t
      field_simp
    unfold B cost
    rw [e,log_mul (by positivity) (exp_pos _).ne',log_exp,log_sqrt (by positivity)]
    have h : t*(R+q/12) = (q:ℝ)/2 := by
      unfold t v
      field_simp
    linarith
  rw [← z]
  apply le_of_mul_le_mul_left _ m
  linarith [mul_le_mul_of_nonneg_left hi tp.le]

def bit (x : Row n) (i : Fin n) : ℝ := if i ∈ x then 1 else 0
abbrev Vec (n : ℕ) := Fin n → ℝ
def center (T : Pop n) (i : Fin n) := (∑ x ∈ T, bit x i) / size T
def sq (x : Row n) (p : Vec n) := ∑ i, (bit x i - p i)^2
def risk (T : Pop n) (p : Vec n) := ∑ x ∈ T, sq x p
theorem centroid (T : Pop n) (i : Fin n) :
    ∑ x ∈ T, bit x i = size T * center T i := by
  rcases T.eq_empty_or_nonempty with e|ht
  · simp [e,size]
  have h : 0 < size T := by unfold size;exact_mod_cast card_pos.mpr ht
  rw [center,mul_div_cancel₀ _ h.ne']
theorem pythagoras (T : Pop n) (p : Vec n) :
    risk T p = risk T (center T) + size T * ∑ i, (center T i - p i)^2 := by
  unfold risk sq
  rw [sum_comm,sum_comm (s := T),mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e (x : Row n) : (bit x i-p i)^2 = (bit x i-center T i)^2 +
      bit x i*(2*(center T i-p i)) + (p i^2-center T i^2) := by ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,centroid,sum_const,nsmul_eq_mul]
  unfold size
  ring
theorem query (S x : Row n) : ∑ i ∈ S, bit x i = ((S ∩ x).card:ℝ) := by
  simp [bit]
theorem martingale (T : Pop n) (S : Row n) (j : ℕ) (ne : (cell T S j).Nonempty) :
    ∑ i ∈ S, center (cell T S j) i = (j:ℝ) := by
  let U := cell T S j
  have e : 0 < size U := by unfold size;exact_mod_cast card_pos.mpr ne
  apply mul_left_cancel₀ e.ne'
  rw [mul_sum]
  change ∑ i ∈ S, size U * center U i = _
  simp_rw [← centroid]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ U, (j:ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [query,(mem_filter.mp (show x ∈ cell T S j from hx)).2]
    _ = _ := by simp [size]
theorem innovation (T : Pop n) (S : Row n) (j : ℕ) (p : Vec n) :
    (n:ℝ)*risk (cell T S j) (center (cell T S j)) +
    size (cell T S j)*((j:ℝ)-∑ i ∈ S, p i)^2 ≤ (n:ℝ)*risk (cell T S j) p := by
  let U := cell T S j
  rcases (cell T S j).eq_empty_or_nonempty with e|ne
  · simp [e,risk,size]
  have c := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => center U i-p i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib,
    show ∑ i ∈ S, center U i = (j:ℝ) from martingale T S j ne] at c
  have a : (S.card:ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ S : S.card ≤ n)
  have g := c.trans (mul_le_mul a (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f := fun i => (center U i-p i)^2) (by intros; positivity)) (by positivity) (by positivity))
  have z := mul_le_mul_of_nonneg_left g (show 0 ≤ size U from Nat.cast_nonneg _)
  rw [pythagoras (cell T S j) p]
  unfold U at z
  linarith
def posterior (n : ℕ) : Ledger n Unit where
  valid _ _ := True
  W T _ := n * risk T (center T)
  pred T _ S := ∑ i ∈ S, center T i
  next _ _ _ _ := ()
  nn T _ _ := by unfold risk sq; positivity
  empty _ := by simp [risk]
  preserve _ _ _ _ _ _ := trivial
  step T _ S _ _ := by
    rw [←sum_add_distrib]
    apply le_trans (sum_le_sum (fun j _ => innovation T S j (center T)))
    rw [←mul_sum]
    unfold risk
    rw [split]
theorem initialVariance (T : Pop n) :
    (n:ℝ)*risk T (center T) ≤ size T * ((n:ℝ)^2/4) := by
  let p : Vec n := fun _ => 1/2
  have b (x : Row n) (i : Fin n) : (bit x i-p i)^2 = 1/4 := by
    unfold bit p;split <;> norm_num
  have h : risk T p = size T * (n/4) := by
    simp only [risk,sq,b,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,size]
    ring
  have t := pythagoras T p
  have v : 0 ≤ size T * ∑ i, (center T i-p i)^2 := by unfold size;positivity
  have c : risk T (center T) ≤ size T * (n/4) := by linarith
  linarith [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) n)]
theorem posteriorBound (A : Ask n) (hq : 0 < q)
    (T : Pop n) (inj : Set.InjOn (fun x => run A x q []) ↑T) :
    (T.card:ℝ) ≤ exp (B q ((n:ℝ)^2/4)) :=
  optimize (posterior n) A hq T () trivial inj (by positivity) (initialVariance T)

def prob (p : Vec n) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def live (x : Row n) (p : Vec n) := ∀ i ∈ x, 0 < p i
def mass (S : Row n) (p : Vec n) := ∑ i ∈ S, p i
def score (k : ℕ) (x : Row n) (p : Vec n) := ∑ i ∈ x, (log (k:ℝ) + log (p i))
def loss (k : ℕ) (x : Row n) (p : Vec n) := -(k:ℝ)/2 * score k x p
theorem lossPos (hk : 0 < k) {x : Row n} {p : Vec n} (hp : prob p)
    (hx : x.card = k) (hl : live x p) : 0 ≤ loss k x p := by
  have e := sum_le_sum (s := x) (f := fun i => log (k:ℝ) + log (p i))
    (g := fun i => k*p i-1) (by
      intro i hi
      have a := hl i hi
      rw [←log_mul (by positivity) a.ne']
      exact log_le_sub_one_of_pos (by positivity))
  rw [sum_sub_distrib,←mul_sum,sum_const,hx,nsmul_eq_mul,mul_one] at e
  have u : ∑ i ∈ x,p i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ x) (fun i _ _ => hp.1 i)).trans_eq hp.2
  exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
    (e.trans (by nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)]))

theorem decompose (S x : Row n) (p : Vec n) :
    (∑ i ∈ S ∩ x, p i) + (∑ i ∈ Sᶜ ∩ x, p i) = ∑ i ∈ x, p i := by
  have h := sum_filter_add_sum_filter_not x (fun i => i ∈ S) p
  rw [show x.filter (fun i => i ∈ S) = S ∩ x by ext;simp [and_comm],
    show x.filter (fun i => i ∉ S) = Sᶜ ∩ x by ext;simp [and_comm] ] at h
  exact h
theorem other (S : Row n) {p : Vec n} (hp : prob p) : mass Sᶜ p = 1-mass S p := by
  have h := decompose S univ p
  simp only [inter_univ,hp.2] at h
  unfold mass;linarith
theorem support (S : Row n) {x : Row n} {p : Vec n} (hp : prob p) (hl : live x p)
    (i : Fin n) (hi : i ∈ S ∩ x) : 0 < mass S p :=
  (hl i (mem_inter.mp hi).2).trans_le
    (single_le_sum (fun j _ => hp.1 j) (mem_inter.mp hi).1)
def tilt (p : Vec n) (S : Row n) (a : ℝ) : Vec n :=
  fun i => if i ∈ S then p i*(a/mass S p) else p i*((1-a)/(1-mass S p))
theorem tilted (S : Row n) {p : Vec n} (hp : prob p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 < mass S p) (hb' : mass S p < 1) : prob (tilt p S a) := by
  have r := sub_pos.mpr hb'
  constructor
  · intro i
    have u := hp.1 i
    have v := sub_nonneg.mpr ha'
    unfold tilt;split <;> positivity
  have e := decompose S univ (tilt p S a)
  simp only [inter_univ] at e
  rw [← e]
  have y : ∑ i ∈ S, tilt p S a i = mass S p*(a/mass S p) := by
    unfold mass
    rw [sum_mul];exact sum_congr rfl fun i hi => ite_eq_left hi
  have z : ∑ i ∈ Sᶜ, tilt p S a i = mass Sᶜ p*((1-a)/(1-mass S p)) := by
    unfold mass
    rw [sum_mul];exact sum_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)
  rw [y,z,other S hp,mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ r.ne']
  ring
theorem side (U : Row n) {p v : Vec n} (hp : ∀ i ∈ U, 0 < p i)
    (ht : ∀ i ∈ U, v i = p i*(a/b)) (hb : 0 < b)
    (ha : (U.card:ℝ) = k*a) :
    (∀ i ∈ U, 0 < v i) ∧
    (∑ i ∈ U, ((log (k:ℝ)+log (v i))-(log (k:ℝ)+log (p i)))) =
      (U.card:ℝ)*(log a-log b) := by
  have posA (i : Fin n) (hi : i ∈ U) : 0 < a := by
    have e : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    exact pos_of_mul_pos_right (ha ▸ e : 0 < (k:ℝ)*a) (Nat.cast_nonneg _)
  constructor
  · intro i hi
    rw [ht i hi]
    exact mul_pos (hp i hi) (div_pos (posA i hi) hb)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro i hi
  have e := posA i hi
  rw [ht i hi,log_mul (hp i hi).ne' (by positivity),log_div e.ne' hb.ne']
  ring

def update (k : ℕ) (p : Vec n) (S : Row n) (j : ℕ) :=
  if 0 < mass S p ∧ mass S p < 1 then tilt p S ((j:ℝ)/k) else p

theorem drop (S x : Row n) (hk : 0 < k) (hx : x.card = k)
    {p : Vec n} (hp : prob p) (hl : live x p) :
    let j := (S ∩ x).card
    let v := update k p S j
    prob v ∧ live x v ∧ loss k x v + ((j:ℝ)-k*mass S p)^2 ≤ loss k x p := by
  intro j v
  have kp : 0 < (k:ℝ) := by positivity
  let a := (j:ℝ)/k
  have he : (j:ℝ) = k*a := (mul_div_cancel₀ _ kp.ne').symm
  have hc : ((Sᶜ ∩ x).card:ℝ) = k*(1-a) := by
    have u := decompose S x (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,hx] at u
    change (j:ℝ) + _ = _ at u
    linarith
  have u : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) kp.le
  have w : a ≤ 1 := by
    apply le_of_mul_le_mul_left _ kp
    linarith [Nat.cast_nonneg (α := ℝ) (Sᶜ ∩ x).card]
  by_cases e : 0 < mass S p ∧ mass S p < 1
  · obtain ⟨l,le⟩ := side (S ∩ x) (v := tilt p S a)
      (fun i hi => hl i (mem_inter.mp hi).2)
      (fun i hi => ite_eq_left (mem_inter.mp hi).1) e.1 he
    obtain ⟨r,re⟩ := side (Sᶜ ∩ x) (v := tilt p S a)
      (fun i hi => hl i (mem_inter.mp hi).2)
      (fun i hi => ite_eq_right (mem_compl.mp (mem_inter.mp hi).1)) (sub_pos.mpr e.2) hc
    rw [show v = tilt p S a from ite_eq_left e]
    refine ⟨tilted S hp u w e.1 e.2,?_,?_⟩
    · intro i hi
      by_cases im : i ∈ S
      · exact l i (mem_inter.mpr ⟨im,hi⟩)
      exact r i (mem_inter.mpr ⟨mem_compl.mpr im,hi⟩)
    have z := decompose S x (fun i => (log (k:ℝ)+log (tilt p S a i))-(log (k:ℝ)+log (p i)))
    rw [le,re,sum_sub_distrib,hc,he] at z
    change _ = score k x (tilt p S a) - score k x p at z
    have t := mul_le_mul_of_nonneg_left (pinsker u w e.1 e.2) (sq_nonneg (k:ℝ))
    unfold loss
    rw [he]
    linarith [congrArg (fun t : ℝ => (k:ℝ)*t) z]
  · have z : (j:ℝ) = k*mass S p := by
      by_cases b : 0 < mass S p
      · have mb : mass S p = 1 := by
          have c : 0 ≤ mass Sᶜ p := sum_nonneg fun i _ => hp.1 i
          rw [other S hp] at c
          exact le_antisymm (by linarith) (le_of_not_gt fun t => e ⟨b,t⟩)
        have empty : Sᶜ ∩ x = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          have h := support Sᶜ hp hl i hi
          rw [other S hp,mb] at h
          linarith
        rw [empty,card_empty,Nat.cast_zero] at hc
        rw [mb];linarith
      have empty : S ∩ x = ∅ := eq_empty_of_forall_notMem (fun i hi => b (support S hp hl i hi))
      have mb : mass S p = 0 := le_antisymm (le_of_not_gt b) (sum_nonneg fun i _ => hp.1 i)
      simp [j,empty,mb]
    rw [show v = p from ite_eq_right e]
    exact ⟨hp,hl,by rw [z];simp⟩

def good (k : ℕ) (T : Pop n) (p : Vec n) := prob p ∧ ∀ x ∈ T, x.card = k ∧ live x p
def debt (k : ℕ) (T : Pop n) (p : Vec n) := ∑ x ∈ T, loss k x p
theorem oneStep (hk : 0 < k) (T : Pop n) (p : Vec n) (S : Row n) (j : ℕ)
    (hv : good k T p) :
    debt k (cell T S j) (update k p S j) +
      size (cell T S j)*((j:ℝ)-k*mass S p)^2 ≤ debt k (cell T S j) p := by
  unfold size debt
  rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨h,e⟩ := mem_filter.mp hx
  have t := (drop S x hk (hv.2 x h).1 hv.1 (hv.2 x h).2).2.2
  simpa only [e] using t
def sequential (n : ℕ) (hk : 0 < k) : Ledger n (Vec n) where
  valid := good k
  W := debt k
  pred _ p S := k*mass S p
  next _ := update k
  nn T p h := sum_nonneg fun x hx => lossPos hk h.1 (h.2 x hx).1 (h.2 x hx).2
  empty _ := by simp [debt]
  preserve T p S j h ne := by
    obtain ⟨x,hx⟩ := ne
    obtain ⟨ax,bx⟩ := mem_filter.mp hx
    refine ⟨bx ▸ (drop S x hk (h.2 x ax).1 h.1 (h.2 x ax).2).1,?_⟩
    intro y hy
    obtain ⟨ay,byy⟩ := mem_filter.mp hy
    exact ⟨(h.2 y ay).1,byy ▸ (drop S y hk (h.2 y ay).1 h.1 (h.2 y ay).2).2.1⟩
  step T p S h _ := by
    rw [←sum_add_distrib]
    exact (sum_le_sum (fun j _ => oneStep hk T p S j h)).trans_eq
      (split T S (fun x => loss k x p))
def R2 (n k : ℕ) := (k:ℝ)^2/2*log ((n:ℝ)/k)
def prior (n : ℕ) : Vec n := fun _ => 1/(n:ℝ)
theorem startGood (hn : 0 < n) (T : Pop n) (ht : ∀ x ∈ T, x.card = k) :
    good k T (prior n) := by
  refine ⟨⟨fun _ => by unfold prior; positivity,?_⟩, fun x h => ⟨ht x h,fun i _ => by unfold prior;positivity⟩⟩
  simp [prior,hn.ne']
theorem initial (hk : 0 < k) (hn : 0 < n) (x : Row n) (hx : x.card = k) :
    loss k x (prior n) = R2 n k := by
  unfold loss score prior R2
  rw [sum_const,hx,nsmul_eq_mul,log_div one_ne_zero (by positivity),log_one,
    log_div (by positivity) (by positivity)]
  ring
theorem layerBound (A : Ask n) (hq : 0 < q) (hk : 0 < k) (hn : k ≤ n)
    (T : Pop n) (ht : ∀ x ∈ T, x.card = k) (inj : Set.InjOn (fun x => run A x q []) ↑T) :
    (T.card:ℝ) ≤ exp (B q (R2 n k)) := by
  have np := hk.trans_le hn
  have h : 1 ≤ (n:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  apply optimize (sequential n hk) A hq T (prior n) (startGood np T ht) inj
    (mul_nonneg (by positivity) (log_nonneg h))
  change debt k T (prior n) ≤ _
  unfold debt size
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => (initial hk np x (ht x hx)).le

#print axioms unitCell
#print axioms rowEntropy
#print axioms pinsker
#print axioms drop
#print axioms chain
#print axioms martingale
#print axioms innovation
#print axioms initialVariance
#print axioms posteriorBound
#print axioms layerBound

end
end QGT.Gauss

namespace QGT.Gauss
noncomputable section
open Finset Real MeasureTheory
open scoped Interval
set_option maxHeartbeats 1600000
variable {a b : ℝ} {n k q : ℕ}
def axis (b z : ℝ) : ℝ := (∫ x in z-1/2..z+1/2, exp (-b*x^2)) / √(π/b)
theorem axisLower (hb : 0 < b) (z : ℝ) : exp (-cost b - b*z^2) ≤ axis b z := by
  have r : 0 < √(π/b) := by positivity
  rw [axis,le_div_iff₀ r]
  apply le_trans _ (unitCell z b)
  rw [← exp_log r,← exp_add]
  exact le_of_eq (congrArg exp (by unfold cost;ring))

theorem axisTotal (hb : 0 < b) (p : ℝ) (N : ℕ) :
    ∑ j ∈ range N, axis b ((j:ℝ)-p) ≤ 1 := by
  let t := fun j : ℕ => (j:ℝ)-p-1/2
  have hi := integrable_exp_neg_mul_sq hb
  unfold axis
  rw [←sum_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = ∑ j ∈ range N, ∫ x in t j..t (j+1), exp (-b*x^2) := by
      apply sum_congr rfl
      intro j _
      rw [show t (j+1) = (j:ℝ)-p+1/2 by simp only [t,Nat.cast_add,Nat.cast_one];ring]
    _ = ∫ x in t 0..t N, exp (-b*x^2) :=
      intervalIntegral.sum_integral_adjacent_intervals (a := t)
        (fun _ _ => hi.intervalIntegrable)
    _ ≤ ∫ x : ℝ, exp (-b*x^2) := by
      rw [intervalIntegral.integral_of_le (by simp [t])]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := integral_gaussian _

def errors (k : ℕ) (A : Ask n) (x : Row n) : ℕ → List ℕ → Vec n → List ℝ
  | 0, _, _ => []
  | m+1, h, p =>
    let j := (A h ∩ x).card
    ((j:ℝ)-k*mass (A h) p) :: errors k A x m (j::h) (update k p (A h) j)
def cube : List ℝ → List ℝ → Prop
  | [], [] => True
  | z::zs, w::ws => z-1/2 < w ∧ w ≤ z+1/2 ∧ cube zs ws
  | _,_ => False
theorem separate (k : ℕ) (A : Ask n) (x y : Row n) (m : ℕ)
    (h : List ℕ) (p : Vec n) (w : List ℝ)
    (hx : cube (errors k A x m h p) w) (hy : cube (errors k A y m h p) w) :
    run A x m h = run A y m h := by
  induction m generalizing h p w with
  | zero => rfl
  | succ m ih =>
    cases w with
    | nil => simp [errors,cube] at hx
    | cons z w =>
      simp only [errors,cube] at hx hy
      have e : (A h ∩ x).card = (A h ∩ y).card := by
        rcases lt_trichotomy (A h ∩ x).card (A h ∩ y).card with l|l|l
        · have s : ((A h ∩ x).card:ℝ)+1 ≤ (A h ∩ y).card := by exact_mod_cast l
          linarith [hx.2.1,hy.1]
        · exact l
        · have s : ((A h ∩ y).card:ℝ)+1 ≤ (A h ∩ x).card := by exact_mod_cast l
          linarith [hy.2.1,hx.1]
      rw [e] at hx
      rw [run,run,e,ih _ _ _ hx.2.2 hy.2.2]

def energy : List ℝ → ℝ
  | [] => 0
  | z::zs => z^2 + energy zs
theorem path (A : Ask n) (x : Row n) (hk : 0 < k) (hx : x.card = k)
    (m : ℕ) (h : List ℕ) (p : Vec n) (hp : prob p) (hl : live x p) :
    energy (errors k A x m h p) ≤ loss k x p := by
  induction m generalizing h p with
  | zero => exact lossPos hk hp hx hl
  | succ m ih =>
    obtain ⟨u,v,e⟩ := drop (A h) x hk hx hp hl
    simp only [errors,energy]
    exact (add_le_add_right (ih _ _ u v) _).trans (by rw [add_comm];exact e)
def boxMass (b : ℝ) : List ℝ → ℝ
  | [] => 1
  | z::zs => axis b z * boxMass b zs
theorem boxLower (hb : 0 < b) (k : ℕ) (A : Ask n) (x : Row n)
    (m : ℕ) (h : List ℕ) (p : Vec n) :
    exp (-(m:ℝ)*cost b - b*energy (errors k A x m h p)) ≤ boxMass b (errors k A x m h p) := by
  induction m generalizing h p with
  | zero => simp [energy,errors,boxMass]
  | succ m ih =>
    simp only [errors,energy,boxMass,Nat.cast_add,Nat.cast_one]
    apply le_trans _ (mul_le_mul (axisLower hb _) (ih _ _) (exp_pos _).le
      ((exp_pos _).le.trans (axisLower hb _)))
    rw [←exp_add];exact le_of_eq (congrArg exp (by ring))

theorem packing (hb : 0 < b) (k : ℕ) (A : Ask n) (m : ℕ) (h : List ℕ)
    (p : Vec n) (T : Pop n) (inj : Set.InjOn (fun x => run A x m h) ↑T) :
    ∑ x ∈ T, boxMass b (errors k A x m h p) ≤ 1 := by
  induction m generalizing h p T with
  | zero =>
    have e : T.card ≤ 1 := card_le_one.mpr (fun x hx y hy => inj hx hy rfl)
    simpa [errors,boxMass] using (show (T.card:ℝ) ≤ 1 by exact_mod_cast e)
  | succ m ih =>
    rw [←split T (A h)]
    apply le_trans _ (axisTotal hb (k*mass (A h) p) (n+1))
    apply sum_le_sum
    intro j _
    let U := cell T (A h) j
    let v := update k p (A h) j
    let z := (j:ℝ)-k*mass (A h) p
    have i : Set.InjOn (fun x => run A x m (j::h)) ↑U := by
      intro x hx y hy he
      obtain ⟨ax,bx⟩ := mem_filter.mp hx
      obtain ⟨ay,byy⟩ := mem_filter.mp hy
      apply inj ax ay
      dsimp only at he ⊢
      rw [run,run,bx,byy,he]
    calc
      _ = axis b z * ∑ x ∈ U, boxMass b (errors k A x m (j::h) v) := by
        rw [mul_sum];apply sum_congr rfl;intro x hx
        simp only [errors,(mem_filter.mp hx).2,boxMass,z,v]
      _ ≤ _ := mul_le_of_le_one_right ((exp_pos _).le.trans (axisLower hb _)) (ih _ _ _ i)

theorem gaussianPacking (A : Ask n) (hq : 0 < q) (hk : 0 < k) (hn : k ≤ n)
    (T : Pop n) (ht : ∀ x ∈ T, x.card = k) (inj : Set.InjOn (fun x => run A x q []) ↑T) :
    (T.card:ℝ) ≤ exp (B q (R2 n k)) := by
  have np := hk.trans_le hn
  have r : 1 ≤ (n:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  let R := R2 n k
  have hr : 0 ≤ R := mul_nonneg (by positivity) (log_nonneg r)
  let v := R/q+1/12
  have vp : 0 < v := by unfold v; positivity
  let t := 1/(2*v)
  have tp : 0 < t := by unfold t; positivity
  have z : (q:ℝ)*cost t + t*R = B q R := by
    have e : 2*π*exp 1*(R/q+1/12) = π/t * exp 1 := by
      change 2*π*exp 1*v = _
      unfold t
      field_simp
    unfold B cost
    rw [e,log_mul (by positivity) (exp_pos _).ne',log_exp,log_sqrt (by positivity)]
    have h : t*(R+q/12) = (q:ℝ)/2 := by
      unfold t v
      field_simp
    linarith
  have h := startGood np T ht
  have c : (T.card:ℝ)*exp (-(B q R)) ≤ 1 := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (packing tp k A q [] (prior n) T inj)
    apply sum_le_sum
    intro x hx
    apply le_trans _ (boxLower tp k A x q [] (prior n))
    rw [exp_le_exp,←z]
    have e := path A x hk (ht x hx) q [] (prior n) h.1 (h.2 x hx).2
    rw [initial hk np x (ht x hx)] at e
    change _ ≤ R at e
    linarith [mul_le_mul_of_nonneg_left e tp.le]
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)] at c
  exact c
#print axioms separate
#print axioms path
#print axioms packing
#print axioms gaussianPacking
def hist (A : Ask n) (q : ℕ) (x : Row n) := run A x q []
def leaves (A : Ask n) (q : ℕ) (X : Pop n) := X.image (hist A q)
theorem representatives (A : Ask n) (q : ℕ) (X : Pop n) :
    ∃ T : Pop n, T ⊆ X ∧ Set.InjOn (hist A q) ↑T ∧ T.card = (leaves A q X).card := by
  let Y := leaves A q X
  have h (y : List ℕ) : ∃ x : Row n, y ∈ Y → x ∈ X ∧ hist A q x = y := by
    by_cases e : y ∈ Y
    · obtain ⟨x,hx,eq⟩ := mem_image.mp e
      exact ⟨x,fun _ => ⟨hx,eq⟩⟩
    exact ⟨∅,fun f => False.elim (e f)⟩
  choose f hf using h
  refine ⟨Y.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (hf i hi).1
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [(hf i hi).2,(hf j hj).2] at he
    rw [he]
  · apply card_image_of_injOn
    intro i hi j hj e
    exact (hf i hi).2.symm.trans ((congrArg (hist A q) e).trans (hf j hj).2)

theorem leafBound (A : Ask n) (q : ℕ) (X : Pop n) (R : ℝ)
    (h : 0 < q → ∀ T : Pop n, T ⊆ X → Set.InjOn (hist A q) ↑T →
      (T.card:ℝ) ≤ exp (B q R)) :
    ((leaves A q X).card:ℝ) ≤ exp (B q R) := by
  obtain ⟨T,ht,hi,e⟩ := representatives A q X
  rw [← e]
  cases q with
  | zero =>
    have u : T.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hi hx hy rfl)
    simpa [B] using (show (T.card:ℝ) ≤ 1 by exact_mod_cast u)
  | succ q => exact h (Nat.succ_pos _) T ht hi

theorem layerLeaves (A : Ask n) (q : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (X : Pop n) (ht : ∀ x ∈ X, x.card = k) :
    ((leaves A q X).card:ℝ) ≤ exp (B q (R2 n k)) :=
  leafBound A q X _ fun hq T sub hi => gaussianPacking A hq hk hn T
    (fun x hx => ht x (sub hx)) hi
theorem cubeLeaves (A : Ask n) (q : ℕ) :
    ((leaves A q univ).card:ℝ) ≤ exp (B q ((n:ℝ)^2/4)) :=
  leafBound A q _ _ fun hq T _ hi => posteriorBound A hq T hi

theorem listBound (A : Ask n) (q L : ℕ) (X : Pop n) (R : ℝ)
    (hb : ((leaves A q X).card:ℝ) ≤ exp (B q R))
    (D : List ℕ → Pop n) (hd : ∀ y, (D y).card ≤ L) :
    ((X.filter (fun x => x ∈ D (hist A q x))).card:ℝ) ≤ L * exp (B q R) := by
  let Y := leaves A q X
  have s : X.filter (fun x => x ∈ D (hist A q x)) ⊆ Y.biUnion D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (hist A q) a,b⟩
  have u := (card_le_card s).trans (card_biUnion_le.trans
    (sum_le_sum (s := Y) (fun y _ => hd y)))
  rw [sum_const,smul_eq_mul,mul_comm] at u
  exact (Nat.cast_le.mpr u).trans (by rw [Nat.cast_mul];exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
#print axioms representatives
#print axioms layerLeaves
#print axioms cubeLeaves
#print axioms listBound

end
end QGT.Gauss

namespace QGT.Gauss
noncomputable section
open Finset Real MeasureTheory
open scoped Interval
set_option maxHeartbeats 1600000
variable {a b : ℝ} {n k q : ℕ}
def post (k : ℕ) (T : Pop n) : Vec n := fun i => center T i / k
def kl (p v : Vec n) := ∑ i, p i * (log (p i)-log (v i))
def entropy (p : Vec n) := - ∑ i, p i * log (p i)
def wt (k : ℕ) (T : Pop n) := ∀ x ∈ T, x.card = k
theorem sumBit (T : Pop n) (f : Fin n → ℝ) :
    ∑ x ∈ T, ∑ i ∈ x, f i = size T * ∑ i, center T i * f i := by
  have e (x : Row n) : ∑ i, bit x i * f i = ∑ i ∈ x, f i := by
    simp [bit,ite_mul]
  simp_rw [←e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [←sum_mul,centroid,mul_assoc]
theorem postValid (hk : 0 < k) {T : Pop n} (ht : wt k T) (ne : T.Nonempty) :
    good k T (post k T) := by
  have sp : 0 < size T := by unfold size;exact_mod_cast card_pos.mpr ne
  have h (x : Row n) (i : Fin n) : 0 ≤ bit x i := by unfold bit;split <;> norm_num
  constructor
  · refine ⟨fun i => div_nonneg (div_nonneg (sum_nonneg (fun x _ => h x i)) sp.le)
      (Nat.cast_nonneg _),?_⟩
    have z := sumBit T (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at z
    have e : ∑ x ∈ T, (x.card:ℝ) = size T*k := by
      unfold size
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun x hx => by rw [ht x hx]
    rw [e] at z
    unfold post
    rw [← sum_div,←mul_left_cancel₀ sp.ne' z,div_self (by positivity)]
  · intro x hx
    refine ⟨ht x hx,?_⟩
    intro i hi
    have t : 0 < ∑ y ∈ T, bit y i := lt_of_lt_of_le
      (show 0 < bit x i by simp [bit,hi]) (single_le_sum (fun y _ => h y i) hx)
    exact div_pos (div_pos t sp) (by positivity)

theorem klIdentity (hk : 0 < k) (T : Pop n) (p : Vec n) :
    debt k T p - debt k T (post k T) = size T * ((k:ℝ)^2/2) * kl (post k T) p := by
  have e (i : Fin n) : center T i = (k:ℝ)*post k T i :=
    (mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)).symm
  unfold debt loss score kl
  rw [←mul_sum,←mul_sum,sumBit,sumBit,←mul_sub,←mul_sub,←sum_sub_distrib,
      mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e]
  ring

theorem bestPost (hk : 0 < k) {T : Pop n} {p : Vec n} (ht : good k T p) :
    debt k T (post k T) ≤ debt k T p := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e,debt]
  have hv := postValid hk (fun x hx => (ht.2 x hx).1) ne
  have dom (i : Fin n) (hi : 0 < post k T i) : 0 < p i := by
    by_contra hn
    have z (x) (hx : x ∈ T) : bit x i = 0 := by
      have ng : i ∉ x := fun h => hn ((ht.2 x hx).2 i h)
      simp [bit,ng]
    simp [post,center,sum_eq_zero z] at hi
  have v (i : Fin n) : post k T i - p i ≤ post k T i * (log (post k T i)-log (p i)) := by
    rcases (hv.1.1 i).eq_or_lt with e|e
    · rw [←e];linarith [ht.1.1 i]
    have u := dom i e
    have h := log_le_sub_one_of_pos (div_pos u e)
    rw [log_div u.ne' e.ne'] at h
    have z := mul_le_mul_of_nonneg_right h e.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ e.ne'] at z
    linarith
  have z := sum_le_sum (s := univ) (fun i _ => v i)
  rw [sum_sub_distrib,hv.1.2,ht.1.2,sub_self] at z
  rw [←sub_nonneg,klIdentity hk]
  exact mul_nonneg (by unfold size;positivity) z

theorem towerDebt (hk : 0 < k) (T : Pop n) (S : Row n) :
    debt k T (post k T) - ∑ j ∈ range (n+1), debt k (cell T S j) (post k (cell T S j)) =
      ∑ j ∈ range (n+1), size (cell T S j) * ((k:ℝ)^2/2) *
        kl (post k (cell T S j)) (post k T) := by
  have e : debt k T (post k T) = ∑ j ∈ range (n+1), debt k (cell T S j) (post k T) :=
    (split T S (fun x => loss k x (post k T))).symm
  rw [e, ←sum_sub_distrib]
  exact sum_congr rfl fun j _ => klIdentity hk _ _

theorem entropyDebt (hk : 0 < k) (T : Pop n) (h : wt k T) :
    debt k T (post k T) = size T * ((k:ℝ)^2/2) * (entropy (post k T)-log k) := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e,debt,size]
  have v := (postValid hk h ne).1.2
  have u : ∑ i, post k T i * log (k:ℝ) = log k := by rw [←sum_mul,v,one_mul]
  have e (i : Fin n) : center T i = (k:ℝ)*post k T i :=
    (mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)).symm
  have t : ∑ i, center T i * (log (k:ℝ) + log (post k T i)) =
      k * (log (k:ℝ) - entropy (post k T)) := by
    simp_rw [e,mul_assoc,mul_add]
    rw [sum_add_distrib,←mul_sum,←mul_sum,u]
    unfold entropy
    ring
  unfold debt loss score
  rw [←mul_sum,sumBit,t]
  ring
def posteriorKL (n : ℕ) (hk : 0 < k) : Ledger n Unit where
  valid T _ := wt k T
  W T _ := debt k T (post k T)
  pred T _ S := k * mass S (post k T)
  next _ _ _ _ := ()
  nn T _ ht := by
    rcases T.eq_empty_or_nonempty with e|ne
    · simp [e,debt]
    exact (sequential n hk).nn T _ (postValid hk ht ne)
  empty _ := by simp [debt]
  preserve _ _ _ _ h _ := fun x hx => h x (mem_filter.mp hx).1
  step T _ S h ne := by
    have v := postValid hk h ne
    apply le_trans _ ((sequential n hk).step T _ S v ne)
    apply add_le_add_left
    apply sum_le_sum
    intro j _
    rcases (cell T S j).eq_empty_or_nonempty with e|nE
    · change debt k _ _ ≤ debt k _ _
      rw [e];simp [debt]
    exact bestPost hk ((sequential n hk).preserve T _ S j v nE)

theorem posteriorLayer (A : Ask n) (hq : 0 < q) (hk : 0 < k) (hn : k ≤ n)
    (T : Pop n) (ht : wt k T) (inj : Set.InjOn (hist A q) ↑T) :
    (T.card:ℝ) ≤ exp (B q (R2 n k)) := by
  have np := hk.trans_le hn
  have r : 1 ≤ (n:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  apply optimize (posteriorKL n hk) A hq T () ht inj (mul_nonneg (by positivity) (log_nonneg r))
  apply le_trans (bestPost hk (startGood np T ht))
  unfold debt size
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => (initial hk np x (ht x hx)).le
#print axioms bestPost
#print axioms towerDebt
#print axioms entropyDebt
#print axioms posteriorLayer
/-- The total squared innovation over the input set, accumulated over histories. -/
def charge {σ : Type} (D : Ledger n σ) (A : Ask n) :
    ℕ → List ℕ → Pop n → σ → ℝ
  | 0,_,_,_ => 0
  | m+1,h,T,s =>
    let S := A h
    (∑ j ∈ range (n+1), size (cell T S j)*((j:ℝ)-D.pred T s S)^2) +
    ∑ j ∈ range (n+1), charge D A m (j::h) (cell T S j) (D.next T s S j)
theorem zeroCharge {σ : Type} (D : Ledger n σ) (A : Ask n) (q : ℕ) (h : List ℕ) (s : σ) :
    charge D A q h ∅ s = 0 := by
  induction q generalizing h s with
  | zero => rfl
  | succ q ih => simp [charge,cell,size,ih]
theorem telescope {σ : Type} (D : Ledger n σ) (A : Ask n) (m : ℕ)
    (h : List ℕ) (T : Pop n) (s : σ) (hv : D.valid T s) :
    charge D A m h T s ≤ D.W T s := by
  induction m generalizing h T s with
  | zero => exact D.nn T s hv
  | succ m ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · rw [e,zeroCharge,D.empty]
    rw [charge,add_comm]
    apply le_trans _ (D.step T s (A h) hv ne)
    apply add_le_add_left
    apply sum_le_sum
    intro j _
    rcases (cell T (A h) j).eq_empty_or_nonempty with e|ht
    · rw [e,zeroCharge,D.empty]
    exact ih _ _ _ (D.preserve T s (A h) j hv ht)
theorem totalVariance (A : Ask n) (q : ℕ) (T : Pop n) :
    charge (posterior n) A q [] T () ≤ size T * ((n:ℝ)^2/4) :=
  (telescope (posterior n) A q [] T () trivial).trans (initialVariance T)
theorem conditionalMean (T : Pop n) (S : Row n) :
    size T * (posterior n).pred T () S = ∑ x ∈ T, ((S ∩ x).card:ℝ) := by
  change size T * (∑ i ∈ S,center T i) = _
  rw [mul_sum]
  simp_rw [←centroid]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => query S x

theorem samePrediction (hk : 0 < k) (T : Pop n) (S : Row n) :
    (posteriorKL n hk).pred T () S = (posterior n).pred T () S := by
  change (k:ℝ)*(∑ i ∈ S,center T i / k) = ∑ i ∈ S,center T i
  rw [←sum_div,mul_div_cancel₀ _ (by positivity)]
theorem sparseVariance (A : Ask n) (q : ℕ) (hk : 0 < k) (hn : k ≤ n) (T : Pop n)
    (ht : wt k T) : charge (posteriorKL n hk) A q [] T () ≤ size T * R2 n k := by
  have np := hk.trans_le hn
  apply le_trans (telescope (posteriorKL n hk) A q [] T () ht)
  apply le_trans (bestPost hk (startGood np T ht))
  unfold debt size
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => (initial hk np x (ht x hx)).le
#print axioms conditionalMean
#print axioms totalVariance
#print axioms samePrediction
#print axioms sparseVariance

end
end QGT.Gauss

namespace QGT.Gauss
noncomputable section
open Finset Real MeasureTheory
open scoped Interval
set_option maxHeartbeats 1600000
variable {a b : ℝ} {n k q : ℕ}
/-- Log density integrated over one side of a unit box. -/
def integralLog (b z : ℝ) : ℝ :=
  ∫ x in z-1/2..z+1/2, log (exp (-b*x^2)/√(π/b))
theorem meanLog (hb : 0 < b) (z : ℝ) :
    integralLog b z = -cost b - b*z^2 := by
  have e (x : ℝ) : log (exp (-b*x^2)/√(π/b)) =
      (-b)*x^2 - log (√(π/b)) := by rw [log_div (exp_pos _).ne' (by positivity),log_exp]
  unfold integralLog
  simp_rw [e]
  rw [intervalIntegral.integral_sub
      (by apply Continuous.intervalIntegrable;fun_prop)
      (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_const_mul,integral_pow,intervalIntegral.integral_const,
      smul_eq_mul]
  unfold cost;norm_num;ring

/-- The product log density is additive and all side lengths are one. -/
def logBox (b : ℝ) (z : List ℝ) := (z.map (integralLog b)).sum
theorem crossEntropy (hb : 0 < b) (k : ℕ) (A : Ask n) (x : Row n)
    (m : ℕ) (h : List ℕ) (p : Vec n) :
    logBox b (errors k A x m h p) =
      -(m:ℝ)*cost b - b*energy (errors k A x m h p) := by
  induction m generalizing h p with
  | zero => simp [logBox,errors,energy]
  | succ m ih =>
    unfold logBox at *
    simp only [errors,List.map_cons,List.sum_cons,meanLog hb,ih,energy,Nat.cast_add,Nat.cast_one]
    ring

/-- Nonnegativity of KL for the uniform density on disjoint unit boxes,
    evaluated by iterated integration over each box. -/
theorem smoothedKL (hb : 0 < b) (k : ℕ) (A : Ask n) (q : ℕ) (T : Pop n)
    (ne : T.Nonempty) (inj : Set.InjOn (hist A q) ↑T) :
    0 ≤ ∑ x ∈ T, (-log (size T) - logBox b (errors k A x q [] (prior n))) / size T := by
  let z := fun x => errors k A x q [] (prior n)
  have hp : 0 < size T := by unfold size;exact_mod_cast card_pos.mpr ne
  have e (x : Row n) : 1/size T - boxMass b (z x) ≤
      (-log (size T)-logBox b (z x))/size T := by
    have a : exp (logBox b (z x)) ≤ boxMass b (z x) := by
      unfold z
      rw [crossEntropy hb]
      exact boxLower hb k A x q [] (prior n)
    have u := add_one_le_exp (log (size T) + logBox b (z x))
    rw [exp_add,exp_log hp] at u
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [mul_le_mul_of_nonneg_left a hp.le]
  apply le_trans _ (sum_le_sum (s := T) (fun x _ => e x))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show (T.card:ℝ) = size T from rfl,
      mul_one_div,div_self hp.ne']
  exact sub_nonneg.mpr (packing hb k A q [] (prior n) T inj)

theorem uniformEntropy (q : ℕ) (A : Ask n) (hk : 0 < k) (hn : k ≤ n)
    (T : Pop n) (ne : T.Nonempty) (ht : wt k T) (inj : Set.InjOn (hist A q) ↑T)
    (hb : 0 < b) :
    log (size T) ≤ (q:ℝ)*cost b + b*R2 n k := by
  have h := startGood (hk.trans_le hn) T ht
  have hp : 0 < size T := by unfold size;exact_mod_cast card_pos.mpr ne
  have hh := smoothedKL hb k A q T ne inj
  rw [←sum_div] at hh
  have r := (le_div_iff₀ hp).mp hh
  let D := -(log (size T)) + q*cost b + b*R2 n k
  have z : 0 ≤ ∑ _x ∈ T, D := by
    rw [zero_mul] at r
    apply r.trans
    apply sum_le_sum
    intro x hx
    have c := path A x hk (ht x hx) q [] (prior n) h.1 (h.2 x hx).2
    rw [initial hk (hk.trans_le hn) x (ht x hx)] at c
    rw [crossEntropy hb]
    unfold D
    linarith [mul_le_mul_of_nonneg_left c hb.le]
  rw [sum_const,nsmul_eq_mul] at z
  have u := nonneg_of_mul_nonneg_right z hp
  unfold D at u
  linarith
#print axioms meanLog
#print axioms crossEntropy
#print axioms smoothedKL
#print axioms uniformEntropy

end
end QGT.Gauss

namespace QGT.Gauss
noncomputable section
open Finset Real MeasureTheory
open scoped Interval
set_option maxHeartbeats 1600000
variable {a b : ℝ} {n k q : ℕ}
theorem viaKL (A : Ask n) (q : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (X : Pop n) (ht : wt k X) :
    ((leaves A q X).card:ℝ) ≤ exp (B q (R2 n k)) := by
  apply leafBound A q X _
  intro hq T sub inj
  rcases T.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero];exact (exp_pos _).le
  have m : 0 < size T := by unfold size; exact_mod_cast card_pos.mpr ne
  apply (log_le_iff_le_exp m).mp
  have r : 1 ≤ (n:ℝ)/k := (one_le_div (by positivity)).mpr (by exact_mod_cast hn)
  let R := R2 n k
  have hr : 0 ≤ R := mul_nonneg (by positivity) (log_nonneg r)
  let v := R/q+1/12
  have vp : 0 < v := by unfold v; positivity
  let t := 1/(2*v)
  have tp : 0 < t := by unfold t; positivity
  have z : (q:ℝ)*cost t + t*R = B q R := by
    have e : 2*π*exp 1*(R/q+1/12) = π/t * exp 1 := by
      change 2*π*exp 1*v = _
      unfold t
      field_simp
    unfold B cost
    rw [e,log_mul (by positivity) (exp_pos _).ne',log_exp,log_sqrt (by positivity)]
    have h : t*(R+q/12) = (q:ℝ)/2 := by
      unfold t v
      field_simp
    linarith
  rw [← z]
  exact uniformEntropy q A hk hn T ne (fun x hx => ht x (sub hx)) inj tp

theorem gaussianList (A : Ask n) (q L : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (X : Pop n) (ht : wt k X) (D : List ℕ → Pop n) (hd : ∀ y, (D y).card ≤ L) :
    ((X.filter (fun x => x ∈ D (hist A q x))).card:ℝ) ≤ L * exp (B q (R2 n k)) :=
  listBound A q L X _ (viaKL A q hk hn X ht) D hd

theorem posteriorList (A : Ask n) (q L : ℕ)
    (D : List ℕ → Pop n) (hd : ∀ y, (D y).card ≤ L) :
    ((univ.filter (fun x => x ∈ D (hist A q x))).card:ℝ) ≤ L * exp (B q ((n:ℝ)^2/4)) :=
  listBound A q L univ _ (cubeLeaves A q) D hd
#print axioms viaKL
#print axioms gaussianList
#print axioms posteriorList

end
end QGT.Gauss
