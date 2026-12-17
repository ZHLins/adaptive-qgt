import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
namespace QGT.LB
noncomputable section
open Finset Real Filter Topology
set_option maxHeartbeats 1800000
variable {n k q : ℕ} {s t : ℝ}
abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Dist (n : ℕ) := Fin n → ℝ
def Valid (p : Dist n) := (∀ i, 0 < p i) ∧ ∑ i, p i = 1
def score (p : Dist n) (x : Row n) := ∑ i ∈ x, log (x.card*p i)
theorem score_le {p : Dist n} (h : Valid p) (x : Row n) (hx : 0 < x.card) :
    score p x ≤ 0 := by
  have a := sum_le_sum (s := x) fun i _ => log_le_sub_one_of_pos
    (mul_pos (by positivity : 0 < (x.card:ℝ)) (h.1 i))
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at a
  have b : ∑ i ∈ x, p i ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ x)
    (fun i _ _ => (h.1 i).le)).trans_eq h.2
  exact a.trans (sub_nonpos.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) x.card]))

theorem log_step {u : ℝ} (hu : u^2 = t^2) (ht : t^2 ≤ 1/100) :
    u - 51/50*t^2 ≤ log (1+u) := by
  have a : 0 < 1+u := by nlinarith
  have b : 0 < 1-u := by nlinarith
  have c : 0 < 1-t^2 := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr c)
  rw [log_inv,show 1-t^2 = (1+u)*(1-u) by nlinarith,log_mul a.ne' b.ne'] at h
  have le : ((1+u)*(1-u))⁻¹ ≤ 1+51/50*t^2 := by
    rw [inv_le_iff_one_le_mul₀ (mul_pos a b),show (1+u)*(1-u)=1-t^2 by nlinarith]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
  linarith [log_le_sub_one_of_pos b]

def tilt (t : ℝ) (S : Row n) (i : Fin n) := if i ∈ S then t else -t

theorem step {p : Dist n} (h : Valid p) (S : Row n) (j k : ℕ) (ht : 0 < t)
    (ts : t^2 ≤ 1/100) :
    ∃ p' : Dist n, Valid p' ∧ ∀ x : Row n, x.card = k → (S ∩ x).card = j →
    score p x + 2*t*|(j:ℝ) - k*(∑ i ∈ S, p i)| - k*(51/50*t^2) ≤ score p' x := by
  let b := ∑ i ∈ S, p i
  let u := if (k:ℝ)*b ≤ j then t else -t
  have us : u^2 = t^2 := by unfold u;split <;> ring
  let v := tilt u S
  have vs (i) : v i ^ 2 = t^2 := by unfold v tilt;split <;> nlinarith
  have vp (i) : 0 < 1+v i := by nlinarith [vs i]
  let m := ∑ i, p i*(1+v i)
  have eq : m = 1 + (2*b-1)*u := by
    have w (i) : p i*(1+v i) = p i*(1-u) + (if i ∈ S then p i else 0)*(2*u) := by
      unfold v tilt
      split <;> ring
    unfold m
    simp_rw [w]
    rw [sum_add_distrib,← sum_mul,← sum_mul,h.2,← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter]
    unfold b;ring
  have mp : 0 < m := by
    have ne : (univ : Finset (Fin n)).Nonempty := by
      by_contra hh
      have he := not_nonempty_iff_eq_empty.mp hh
      have l := h.2
      rw [he,sum_empty] at l
      norm_num at l
    exact sum_pos (fun i _ => mul_pos (h.1 i) (vp i)) ne
  refine ⟨fun i => p i*(1+v i)/m,⟨fun i => div_pos (mul_pos (h.1 i) (vp i)) mp,
    by rw [← sum_div]; exact div_self mp.ne'⟩,?_⟩
  intro x hx hj
  by_cases kz : k = 0
  · have ze := card_eq_zero.mp (hx.trans kz)
    subst x; simp at hj; simp [score,kz,← hj]
  have kp : (0:ℝ) < k := by positivity
  have each (i) : log (k*p i) + v i - 51/50*t^2 - (m-1) ≤ log (k*(p i*(1+v i)/m)) := by
    rw [← mul_div_assoc,← mul_assoc,log_div (mul_pos (mul_pos kp (h.1 i)) (vp i)).ne' mp.ne',
      log_mul (mul_pos kp (h.1 i)).ne' (vp i).ne']
    linarith [log_step (vs i) ts,log_le_sub_one_of_pos mp]
  have sv : ∑ i ∈ x, v i = (2*j-(k:ℝ))*u := by
    have e (i) : v i = (if i ∈ S then 1 else (0:ℝ))*(2*u)-u := by
      unfold v tilt; split <;> ring
    simp_rw [e]
    rw [sum_sub_distrib,← sum_mul,sum_boole,sum_const,nsmul_eq_mul,
      filter_mem_eq_inter,inter_comm,hj,hx]
    ring
  have sig : t * |(j:ℝ)-k*b| = u*(j-k*b) := by
    unfold u;split
    · next h1 => rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    · next h1 => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h1))]; ring
  have w := sum_le_sum (s := x) (fun i _ => each i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sv,sum_const,sum_const,hx,nsmul_eq_mul,nsmul_eq_mul] at w
  unfold score
  rw [hx]
  apply le_trans _ w
  rw [eq]
  change _ + 2*t*|(j:ℝ)-k*b| - _ ≤ _
  linarith only [sig]

def ramp (s x : ℝ) := exp (min (x/s) 0)
theorem geo {x : ℝ} (sx : x ≤ 0) (sp : 0 < s) :
    exp (x/s) ≤ (s+1)*(ramp s x - ramp s (x-1)) := by
  have r : (s+1) ≤ s*exp (1/s) := by
    have w := mul_le_mul_of_nonneg_left (add_one_le_exp (1/s)) sp.le
    rw [mul_add,mul_div_cancel₀ _ sp.ne',mul_one] at w
    linarith
  have w := mul_le_mul_of_nonneg_right r (exp_pos ((x-1)/s)).le
  rw [mul_assoc,← exp_add,← add_div,show 1+(x-1)=x by ring] at w
  rw [ramp,ramp,min_eq_left (div_nonpos_of_nonpos_of_nonneg sx sp.le),
    min_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) sp.le)]
  linarith

theorem rampMono {x y : ℝ} (sp : 0 < s) (h : x ≤ y) : ramp s x ≤ ramp s y :=
  exp_le_exp.mpr (min_le_min (div_le_div_of_nonneg_right h sp.le) le_rfl)

theorem geoSum (a : ℝ) (N : ℕ) (sp : 0 < s) :
    (∑ j ∈ range N, exp (-|(j:ℝ)-a|/s)) ≤ 2*(s+1) := by
  let F := fun j : ℕ => ramp s ((j:ℝ)-a-1)
  let G := fun j : ℕ => ramp s (a-j)
  have each (j : ℕ) :
      exp (-|(j:ℝ)-a|/s) ≤ (s+1)*((F (j+1)-F j) - (G (j+1)-G j)) := by
    unfold F G
    push_cast
    rw [show (j:ℝ)+1-a-1 = j-a by ring,show a-((j:ℝ)+1)=a-j-1 by ring]
    rcases le_total (j:ℝ) a with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_neg]
      apply le_trans (geo (sub_nonpos.mpr h) sp)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [rampMono sp (by linarith : a-j-1 ≤ a-j)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h),neg_sub]
      apply le_trans (geo (sub_nonpos.mpr h) sp)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [rampMono sp (by linarith : (j:ℝ)-a-1 ≤ j-a)]
  apply le_trans (sum_le_sum (s := range N) fun j _ => each j)
  rw [← mul_sum,sum_sub_distrib,sum_range_sub,sum_range_sub,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ub (x) : ramp s x ≤ 1 := exp_le_one_iff.mpr (min_le_right _ _)
  have lb (x) : 0 < ramp s x := exp_pos _
  unfold F G
  linarith only [ub ((N:ℝ)-a-1),ub (a-(↑(0:ℕ):ℝ)),lb ((↑(0:ℕ):ℝ)-a-1),lb (a-N)]

abbrev Ask (n : ℕ) := List ℕ → Row n
def run (A : Ask n) (x : Row n) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | m+1,h =>
    let a := (A h ∩ x).card
    a :: run A x m (a::h)

theorem count (A : Ask n) (X : Finset (Row n)) (h : List ℕ) (hk : 0 < k)
    (wt : ∀ x ∈ X, x.card = k) (sep : Set.InjOn (fun x => run A x q h) ↑X)
    (sp : 0 < s) (ht : 0 < t) (ts : t^2 ≤ 1/100) (p : Dist n) (vp : Valid p) :
    ∑ x ∈ X, exp (score p x/(2*t*s)) ≤
      (2*(s+1)*exp (k*(51/50*t^2)/(2*t*s)))^q := by
  let W := exp (k*(51/50*t^2)/(2*t*s))
  induction q generalizing X h p with
  | zero =>
    have small : X.card ≤ 1 := card_le_one.mpr fun _ a _ b => sep a b rfl
    rw [pow_zero]
    apply le_trans (b := ∑ _x ∈ X, (1:ℝ))
    · exact sum_le_sum fun x hx => exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (score_le vp x (hk.trans_eq (wt x hx).symm)) (by positivity))
    simpa using (show (X.card:ℝ) ≤ 1 by exact_mod_cast small)
  | succ q ih =>
    let f := fun x : Row n => (A h ∩ x).card
    let a := (k:ℝ) * ∑ i ∈ A h, p i
    let T := (2*(s+1)*W)^q
    have hm (x) (hx : x ∈ X) : f x ∈ range (k+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans_eq (wt x hx)))
    have branch (j : ℕ) :
        ∑ x ∈ X.filter (fun x => f x = j), exp (score p x/(2*t*s)) ≤
          exp (-|(j:ℝ)-a|/s) * (W*T) := by
      obtain ⟨p',vp',he⟩ := step vp (A h) j k ht ts
      let Y := X.filter (fun x => f x = j)
      have si : Set.InjOn (fun x => run A x q (j::h)) ↑Y := by
        intro x hx y hy e
        obtain ⟨ax,ex⟩ := mem_filter.mp hx
        obtain ⟨ay,ey⟩ := mem_filter.mp hy
        apply sep ax ay
        change f x :: run A x q (f x::h) = f y :: run A y q (f y::h)
        rw [ex,ey]
        exact congrArg (List.cons j) e
      have c : ∑ x ∈ Y, exp (score p' x/(2*t*s)) ≤ T :=
        ih Y _ (fun _ hx => wt _ (mem_filter.mp hx).1) si p' vp'
      rw [← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left c (by unfold W; positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨ax,ex⟩ := mem_filter.mp hx
      have l := he x (wt x ax) ex
      unfold W a
      rw [← exp_add,← exp_add,exp_le_exp]
      field_simp
      linarith only [l]
    rw [← sum_fiberwise_of_maps_to hm]
    apply le_trans (sum_le_sum fun j _ => branch j)
    rw [← sum_mul,pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right (geoSum a (k+1) sp)
      (show 0 ≤ W*T by unfold T W; positivity))
    unfold T W
    exact le_of_eq (by ring)

#print axioms count

def layer (n k : ℕ) := (univ : Row n).powersetCard k

theorem entropyLower (hk : 0 < k) (hn : k ≤ n) :
    (k:ℝ)*log ((n:ℝ)/k) ≤ log (n.choose k:ℝ) := by
  let sets := fun x : Row n => Fintype.piFinset (fun _ : Fin k => x)
  have cover : (univ : Finset (Fin k → Fin n)) ⊆ (layer n k).biUnion sets := by
    intro g _
    have le : (univ.image g).card ≤ k := card_image_le.trans (by simp)
    obtain ⟨x,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ (univ.image g))
      le (by simpa using hn : k ≤ (univ : Row n).card)
    exact mem_biUnion.mpr ⟨x,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,
      Fintype.mem_piFinset.mpr (fun i => sub (mem_image_of_mem _ (mem_univ i)))⟩
  have ub := (card_le_card cover).trans card_biUnion_le
  have id (x) (hx : x ∈ layer n k) : (sets x).card = k^k := by
    unfold sets
    rw [Fintype.card_piFinset_const,(mem_powersetCard.mp hx).2]
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,sum_congr rfl id,
    sum_const,smul_eq_mul,layer,card_powersetCard,card_univ,Fintype.card_fin] at ub
  have np : 0 < n := hk.trans_le hn
  have le : ((n:ℝ)/k)^k ≤ n.choose k := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast ub
  have b := log_le_log (by positivity) le
  rw [log_pow] at b
  exact b

theorem finiteBound (A : Ask n) (hk : 0 < k) (hn : k ≤ n)
    (sep : Set.InjOn (fun x => run A x q []) ↑(layer n k))
    (sp : 0 < s) (ht : 0 < t) (ts : t^2 ≤ 1/100) :
    log (n.choose k:ℝ) - log (n.choose k:ℝ)/(2*t*s) ≤
    q * (log (2*(s+1)) + k*(51/50*t^2)/(2*t*s)) := by
  have np := hk.trans_le hn
  let p : Dist n := fun _ => (n:ℝ)⁻¹
  have vp : Valid p := by
    refine ⟨fun _ => by unfold p; positivity,?_⟩
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have wt (x) (hx : x ∈ layer n k) := (mem_powersetCard.mp hx).2
  have h := count A _ _ hk wt sep sp ht ts p vp
  have e (x) (hx : x ∈ layer n k) :
      exp (score p x/(2*t*s)) = exp (-(k*log ((n:ℝ)/k))/(2*t*s)) := by
    unfold p
    rw [score,sum_const,wt x hx,nsmul_eq_mul]
    rw [← div_eq_mul_inv,← inv_div (n:ℝ) (k:ℝ),log_inv,mul_neg]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,layer,card_powersetCard,card_univ,Fintype.card_fin] at h
  have cp := Nat.choose_pos hn
  have le := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_exp,log_pow,log_mul (by positivity) (by positivity),
    log_exp,neg_div,← sub_eq_add_neg] at le
  exact le_trans (sub_le_sub le_rfl (div_le_div_of_nonneg_right (entropyLower hk hn) (by positivity))) le

theorem lnTwoBounds : log 2 ≤ (7:ℝ)/10 ∧ 2/3 ≤ log 2 := by
  constructor
  · have a := log_le_sub_one_of_pos (show (0:ℝ)< 1+7/400 by norm_num)
    have b := log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ (1+7/400)^40 by norm_num)
    rw [log_pow] at b
    norm_num at b
    linarith
  · have h := log_le_sub_one_of_pos (show (0:ℝ)<(1-1/50) by norm_num)
    have e := log_le_log (by norm_num : (0:ℝ)<2⁻¹)
      (show (2:ℝ)⁻¹ ≤ (1-1/50)^34 by norm_num)
    rw [log_pow,log_inv] at e
    norm_num at e
    linarith

theorem algebra {H l : ℝ} (_hp : 0 ≤ H) (hl : 100 ≤ l) (lg : 20*log l ≤ l)
    (bound : H-H/l ≤ q*((l+log l+7/10)/2 + 1/100 + 51/100)) :
    2*(H/log 2) / (l/log 2 + log (l/log 2)/log 2 + 4) ≤ q := by
  have e := lnTwoBounds
  have lp : 0 < l := by linarith
  have tp : 0 < log 2 := log_pos one_lt_two
  have ln : 0 ≤ log l := log_nonneg (by linarith)
  have ll : log (log 2) ≤ -3/10 := by linarith [log_le_sub_one_of_pos tp,e.1]
  have e1 : (l/log 2 + log (l/log 2)/log 2 + 4) * log 2 = l+log l-log (log 2)+4*log 2 := by
    rw [log_div lp.ne' tp.ne',add_mul,add_mul,div_mul_cancel₀ _ tp.ne',div_mul_cancel₀ _ tp.ne']
    ring
  have den : 0 < l/log 2 + log (l/log 2)/log 2 + 4 :=
    pos_of_mul_pos_left (by rw [e1];linarith) tp.le
  rw [div_le_iff₀ den]
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc,mul_assoc (q:ℝ),div_mul_cancel₀ _ tp.ne',e1]
  have h1 : 2*(H/l) ≤ (11/10:ℝ)*q := by
    apply le_of_mul_le_mul_right _ (show 0 < l-1 by linarith)
    rw [mul_assoc, mul_sub (H/l),div_mul_cancel₀ _ lp.ne']
    linarith only [bound,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) q),Nat.cast_nonneg (α := ℝ) q]
  linarith only [bound,h1,mul_le_mul_of_nonneg_left e.2 (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg (α := ℝ) q),Nat.cast_nonneg (α := ℝ) q]

theorem lowerExplicit {l : ℝ} (A : Ask n) (hk : 0 < k) (hn : k ≤ n)
    (sep : Set.InjOn (fun x => run A x q []) ↑(layer n k))
    (hl : 100 ≤ l) (el : log k = l) (lg : 20*log l ≤ l) :
    2*(log (n.choose k:ℝ)/log 2) / (l/log 2 + log (l/log 2)/log 2 + 4) ≤ q := by
  have lp : 0 < l := by linarith
  have kp : (0:ℝ) < k := by positivity
  have cp := Nat.choose_pos hn
  have hp : 0 ≤ log (n.choose k:ℝ) := log_nonneg (by exact_mod_cast cp)
  have big : 200*l ≤ (k:ℝ) := by
    have b : l^3 ≤ (k:ℝ) := by
      rw [← log_le_log_iff (by positivity) kp,el,log_pow]
      norm_num
      linarith
    linarith only [b,mul_le_mul_of_nonneg_right (by nlinarith : 200 ≤ l^2) lp.le]
  let t := √(l/(2*k))
  let s := k*t
  have ht : 0 < t := by unfold t; positivity
  have sp : 0 < s := by unfold s; positivity
  have tt : t^2 = l/(2*k) := sq_sqrt (by positivity)
  have ts : t^2 ≤ 1/100 := by
    rw [tt,div_le_iff₀ (by positivity : 0 < (2:ℝ)*k)]
    linarith
  have prod : 2*t*s = l := by
    unfold s
    rw [show 2*t*(k*t)=2*k*t^2 by ring,tt,mul_div_cancel₀ _ (by positivity)]
  have sq : (2*s)^2 = 2*k*l := by
    calc
      _ = 2*k*(2*t*s) := by unfold s; ring
      _ = _ := by rw [prod]
  have sb : 100 ≤ s := by
    have h : 20000 ≤ (k:ℝ) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h lp.le]
  have small : log (2*(s+1)) ≤ (l+log l+7/10)/2 + 1/100 := by
    have h := congrArg log sq
    rw [log_pow,log_mul (by positivity) lp.ne',log_mul (by norm_num) kp.ne',el] at h
    push_cast at h
    have w : 1/s ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) sb
    rw [show 2*(s+1)=2*s*(1+1/s) by field_simp,log_mul (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (show 0 < 1+1/s by positivity),lnTwoBounds.1]
  have c : (k:ℝ)*(51/50*t^2)/l = 51/100 := by rw [tt];field_simp;ring
  have b := finiteBound A hk hn sep sp ht ts
  rw [prod,c] at b
  apply algebra hp hl lg
  exact b.trans (mul_le_mul_of_nonneg_left (by linarith only [small]) (Nat.cast_nonneg _))

theorem explicitLower :
    ∀ᶠ k : ℕ in atTop, ∀ n q : ℕ, 2*k ≤ n → ∀ A : Ask n,
    Set.InjOn (fun x => run A x q []) ↑(layer n k) →
    let l := log (k:ℝ)/log 2
    let g := log l/log 2
    let H := log (n.choose k:ℝ)/log 2
    2*H/(l+g+4) ≤ q := by
  have g : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => log (log k)/log k) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp g
  filter_upwards [eventually_ge_atTop 1,g.eventually (eventually_ge_atTop 100),
    ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))] with k hk ht hs
  intro n q hn A sep
  change 100 ≤ log (k:ℝ) at ht
  apply lowerExplicit A hk (by omega) sep ht rfl
  have e := (div_lt_iff₀ (by linarith : 0 < log (k:ℝ))).mp
    (show log (log (k:ℝ))/log k < 1/20 from hs)
  linarith

#print axioms finiteBound
#print axioms explicitLower

end
end QGT.LB
