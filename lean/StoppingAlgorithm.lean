import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.Basic

/- Finite quantitative group testing. The group-algebra proof of Lemma 4
   and the finite design argument were developed by OpenAI Codex (GPT-6).
   Lemma 5 uses intermediate proofs by DeepSeek Harness and a completion by Codex.
   The elementary counting lemmas below come from the achievability proof.
   This standalone file is intended to be checked on its own. -/
set_option maxHeartbeats 1600000

/- Finite anti-concentration for fair independent bits.
   The proof takes place entirely in a commutative real group algebra. -/
namespace QGT.Atom
open Finset AddMonoidAlgebra
noncomputable section
variable {G : Type} [AddCommGroup G]
abbrev Poly (G : Type) [AddCommGroup G] := AddMonoidAlgebra ℝ G
def point (v : G) : Poly G := single v 1
def step (v : G) := point v + point (-v)
def rev : Poly G →+* Poly G := mapDomainRingHom ℝ (AddEquiv.neg G).toAddMonoidHom

theorem point_mul (x y : G) : point x * point y = point (x+y) := by
  rw [point,point,single_mul_single,one_mul]; rfl

theorem point_zero : point (0:G) = 1 := rfl

theorem rev_point (x : G) : rev (point x) = point (-x) := by
  change mapDomain (fun v : G => -v) (single x (1:ℝ)) = _
  rw [mapDomain_single]
  rfl

theorem rev_step (x : G) : rev (step x) = step x := by
  rw [step,map_add,rev_point,rev_point,neg_neg,add_comm]

theorem negCoeff (P : Poly G) (x : G) : (rev P).coeff (-x) = P.coeff x := by
  change (mapDomain (fun v : G => -v) P).coeff (-x) = _
  rw [coeff_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective (f := fun v : G => -v)
    (fun _ _ h => neg_injective h) _ _

theorem pos (P : Poly G) : 0 ≤ (P * rev P).coeff 0 := by
  classical
  rw [coeff_mul]
  unfold Finsupp.sum
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  dsimp only
  split
  next h =>
    have e : y = -x := by exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    rw [e, negCoeff]
    exact mul_self_nonneg _
  next => exact le_rfl

theorem shift (P : Poly G) (x z : G) :
    (P * point x).coeff z = P.coeff (z + -x) := by
  rw [point,coeff_mul_single_apply,mul_one]

def energy (P : Poly G) := (P^2).coeff 0

theorem paired {P Q : Poly G} (hp : rev P = P) (hq : rev Q = Q) (z : G) :
    2*(P*Q).coeff z ≤ energy P + energy Q := by
  have e := pos (P - Q * point z)
  rw [map_sub,map_mul,rev_point,hp,hq] at e
  have id : (P - Q * point z) * (P - Q * point (-z)) =
      P^2 + Q^2 - P*Q*point z - P*Q*point (-z) := by
    calc
      _ = P^2 + Q^2 * (point z * point (-z)) - P*Q*point z - P*Q*point (-z) := by ring
      _ = _ := by rw [point_mul,add_neg_cancel,point_zero,mul_one]
  have sym := negCoeff (P*Q) z
  rw [map_mul,hp,hq] at sym
  rw [id,coeff_sub,Finsupp.sub_apply,coeff_sub,Finsupp.sub_apply,
    coeff_add,Finsupp.add_apply,shift,shift,zero_add,zero_add,neg_neg,sym] at e
  unfold energy
  linarith only [e]

theorem smooth {P Q W : Poly G} (hp : rev P = P) (hq : rev Q = Q) (hw : rev W = W) :
    2 * energy (P*Q*W) ≤ energy (P*P*W) + energy (Q*Q*W) := by
  have h := paired (P := P*P*W) (Q := Q*Q*W)
    (by rw [map_mul,map_mul,hp,hw]) (by rw [map_mul,map_mul,hq,hw]) 0
  rw [show P*P*W*(Q*Q*W) = (P*Q*W)^2 by ring] at h
  exact h

/-- The energy of a product of s symmetric factors is at most the largest
    energy of a pure s-th power. Maximize over assignments with replacement,
    then maximize the number of occurrences of one distinguished letter. -/
theorem pureDominates {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (V : J → Poly G) (hv : ∀ j, rev (V j) = V j)
    {B : ℝ} (hb : ∀ j, energy ((V j)^(Fintype.card I)) ≤ B)
    (f : I → J) : energy (∏ i, V (f i)) ≤ B := by
  classical
  let score (g : I → J) := energy (∏ i, V (g i))
  have z (g : I → J) (a : J) (h : ∀ i, g i = a) : score g ≤ B := by
    unfold score
    simp_rw [h,prod_const,card_univ]
    exact hb a
  cases isEmpty_or_nonempty I with
  | inl hi => exact z f (Classical.arbitrary J) (fun i => isEmptyElim i)
  | inr hi =>
    obtain ⟨g,_,hg⟩ := exists_max_image univ score univ_nonempty
    obtain ⟨i₀⟩ := hi
    let a := g i₀
    let wins := (univ : Finset (I → J)).filter (fun u => score u = score g)
    have gw : g ∈ wins := mem_filter.mpr ⟨mem_univ _,rfl⟩
    let occ (u : I → J) := univ.filter (fun i => u i = a)
    obtain ⟨u,hu,top⟩ := exists_max_image wins (fun v => (occ v).card) ⟨g,gw⟩
    have uw : score u = score g := (mem_filter.mp hu).2
    have present : (occ u).Nonempty := card_pos.mp ((card_pos.mpr
      (show (occ g).Nonempty from ⟨i₀,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)).trans_le (top g gw))
    obtain ⟨i,hi⟩ := present
    have ha : u i = a := (mem_filter.mp hi).2
    apply le_trans (hg f (mem_univ _))
    rw [← uw]
    apply z u a
    intro j
    by_contra hj
    have ij : j ≠ i := fun h => hj (h.symm ▸ ha)
    let v := Function.update u j a
    let w := Function.update u i (u j)
    let S := ((univ : Finset I).erase i).erase j
    let W := ∏ l ∈ S, V (u l)
    have hw : rev W = W := by unfold W; rw [map_prod]; simp_rw [hv]
    have formula (p : I → J) (same : ∀ l ∈ S, p l = u l) :
        score p = energy (V (p i) * V (p j) * W) := by
      have e : (∏ l ∈ S, V (p l)) = W :=
        prod_congr rfl (fun l hl => congrArg V (same l hl))
      unfold score
      rw [← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ _ (mem_erase.mpr ⟨ij,mem_univ j⟩), ← mul_assoc, e]
    have vu : score v = energy (V a * V a * W) := by
      rw [formula v (fun l hl => Function.update_of_ne (mem_erase.mp hl).1 _ _)]
      simp only [v, Function.update_of_ne ij.symm, Function.update_self, ha]
    have wu : score w = energy (V (u j) * V (u j) * W) := by
      rw [formula w (fun l hl => Function.update_of_ne
        (mem_erase.mp (mem_erase.mp hl).2).1 _ _)]
      simp only [w, Function.update_of_ne ij, Function.update_self]
    have sm := smooth (hv a) (hv (u j)) hw
    have us := formula u (fun _ _ => rfl)
    rw [ha] at us
    rw [← us,← vu,← wu] at sm
    have vw : v ∈ wins := mem_filter.mpr ⟨mem_univ _,by
      linarith only [sm,hg v (mem_univ _),hg w (mem_univ _),uw]⟩
    have sub : occ u ⊆ occ v := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      have lj : l ≠ j := by intro h; subst l; exact hj hl'
      exact mem_filter.mpr ⟨mem_univ _,(Function.update_of_ne lj _ _).trans hl'⟩
    have lt : occ u ⊂ occ v := (ssubset_iff_of_subset sub).mpr
      ⟨j, mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _⟩,
       fun h => hj (mem_filter.mp h).2⟩
    exact (not_lt_of_ge (top v vw)) (card_lt_card lt)

theorem product_single {I : Type} (S : Finset I) (v : I → G) (w : I → ℝ) :
    (∏ i ∈ S, single (v i) (w i)) = single (∑ i ∈ S, v i) (∏ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact one_def
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih,single_mul_single]

theorem expand (v : G) (m : ℕ) :
    step v ^ m = ∑ j ∈ range (m+1), single (j • v + (m-j) • (-v)) (m.choose j : ℝ) := by
  rw [step, point,point,add_pow]
  apply sum_congr rfl
  intro j _
  have c : (↑(m.choose j) : Poly G) = single (0:G) (m.choose j : ℝ) := by
    apply AddMonoidAlgebra.ext
    rw [coeff_natCast,coeff_single]
  rw [single_pow,single_pow,single_mul_single,c,single_mul_single,one_pow,
      one_pow,one_mul,one_mul,add_zero]

variable [Module ℝ G]

theorem balanced {I : Type} [Fintype I] {v : I → G} (hv : LinearIndependent ℝ v)
    (s : ℕ) (p : I → ℕ) :
    (∑ i, ((p i) • v i + (2*s-p i) • (-v i))) = 0 ↔ p = fun _ => s := by
  constructor
  · intro e
    have lin : ∑ i, ((p i:ℝ) - ((2*s-p i : ℕ) : ℝ)) • v i = 0 := by
      simp only [sub_smul,Nat.cast_smul_eq_nsmul]
      simpa only [smul_neg,sub_eq_add_neg] using e
    funext i
    have h := Fintype.linearIndependent_iff.mp hv _ lin i
    have eq : p i = 2*s-p i := by exact_mod_cast (sub_eq_zero.mp h)
    omega
  · rintro rfl
    simp [show 2*s-s = s by omega]

/-- Linear independence makes the origin coefficient a product of
    central binomial coefficients, one per column. -/
theorem purePower {I : Type} [Fintype I] {v : I → G} (hv : LinearIndependent ℝ v)
    (s : ℕ) :
    energy ((∏ i, step (v i))^s) = (Nat.centralBinom s : ℝ)^Fintype.card I := by
  classical
  unfold energy
  rw [← pow_mul, Nat.mul_comm s 2, ← prod_pow]
  simp_rw [expand]
  rw [prod_univ_sum,coeff_sum,Finsupp.finsetSum_apply]
  let u := fun _ : I => s
  have mem : u ∈ Fintype.piFinset (fun _ : I => range (2*s+1)) :=
    Fintype.mem_piFinset.mpr fun i => mem_range.mpr (by unfold u; omega)
  rw [sum_eq_single_of_mem u mem]
  · rw [product_single, coeff_single, Finsupp.single_apply,ite_eq_left ((balanced hv s u).mpr rfl)]
    simp [u,Nat.centralBinom_eq_two_mul_choose]
  · intro p _ h
    rw [product_single, coeff_single,Finsupp.single_apply, ite_eq_right (fun e => h ((balanced hv s p).mp e))]

omit [Module ℝ G] in
theorem invariant {I : Type} (U : Finset I) (v : I → G) :
    rev (∏ i ∈ U, step (v i)) = ∏ i ∈ U, step (v i) := by
  rw [map_prod]
  simp_rw [rev_step]

variable {J I : Type} {r s : ℕ}

theorem halfBound [Fintype I] [Nonempty I] (v : J → G) (S : I → Finset J)
    (hs : ∀ i, (S i).card = r ∧ LinearIndependent ℝ (fun j : S i => v j))
    (U : Finset I) (hu : U.card = s) :
    energy (∏ i ∈ U, ∏ j ∈ S i, step (v j)) ≤ (Nat.centralBinom s : ℝ)^r := by
  let V := fun i => ∏ j ∈ S i, step (v j)
  have p (i : I) : energy ((V i)^(Fintype.card U)) ≤ (Nat.centralBinom s : ℝ)^r := by
    have z := purePower (hs i).2 s
    rw [prod_coe_sort (S i) (fun j => step (v j)), Fintype.card_coe, (hs i).1] at z
    rw [Fintype.card_coe,hu]
    exact z.le
  have h := pureDominates V (fun i => invariant (S i) v) p (fun i : U => i.val)
  rw [prod_coe_sort] at h
  exact h

/- Adjoining an unconstrained column can multiply the largest atom count
    by at most two. -/
omit [Module ℝ G] in
theorem extras (P : Poly G) (v : J → G) (T : Finset J) (B : ℝ)
    (h : ∀ z, P.coeff z ≤ B) (z : G) :
    (P * ∏ j ∈ T, step (v j)).coeff z ≤ 2^T.card * B := by
  classical
  induction T using Finset.induction_on generalizing z with
  | empty => simpa using h z
  | @insert j T hj ih =>
    rw [prod_insert hj,card_insert_of_notMem hj,pow_succ,
      mul_comm (step (v j)),← mul_assoc,step,mul_add,coeff_add,Finsupp.add_apply,shift,shift]
    linarith only [ih (z + -v j),ih (z + - -v j)]

/-- Count signed sums by their coefficients. -/
theorem subsetCount [DecidableEq G] [DecidableEq J] (v : J → G) (T : Finset J) (z : G) :
    (#(T.powerset.filter (fun U => (∑ j ∈ U, v j) = z)) : ℝ) =
      (∏ j ∈ T, step (v j)).coeff (z+z - ∑ j ∈ T, v j) := by
  classical
  rw [← sum_boole]
  unfold step
  rw [prod_add,coeff_sum,Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro U hu
  have e := sum_sdiff (f := v) (mem_powerset.mp hu)
  have eq : ((∑ j ∈ U, v j) + ∑ j ∈ T \ U, -v j) = z+z-(∑ j ∈ T, v j) ↔
      (∑ j ∈ U, v j) = z := by
    rw [sum_neg_distrib,← e]
    constructor
    · intro ha
      have b : (∑ j ∈ U, v j) + (∑ j ∈ U, v j) = z+z := by
        calc
          _ = ((∑ j ∈ U, v j) + -(∑ j ∈ T \ U, v j)) +
              ((∑ j ∈ T \ U, v j) + (∑ j ∈ U, v j)) := by abel
          _ = _ := by rw [ha, sub_add_cancel]
      rw [← two_smul ℝ,← two_smul ℝ] at b
      have c := congrArg (fun x : G => (2:ℝ)⁻¹ • x) b
      simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul] using c
    · intro h; rw [h]; abel
  unfold point
  rw [product_single,product_single,single_mul_single,coeff_single,Finsupp.single_apply]
  simp only [eq,prod_const_one,one_mul]

def atom [Fintype J] [DecidableEq G] (v : J → G) (z : G) : ℝ :=
  (#((univ : Finset J).powerset.filter (fun U => (∑ j ∈ U, v j) = z)) : ℝ) /
    2^Fintype.card J

def central (s : ℕ) := (Nat.centralBinom s : ℝ) / 4^s

/-- Keep any 2s of the available blocks. The remaining columns are arbitrary. -/
theorem central_bound [Fintype I] [Nonempty I] [Fintype J] [DecidableEq G]
    (v : J → G) (S : I → Finset J)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hs : ∀ i, (S i).card = r ∧ LinearIndependent ℝ (fun j : S i => v j))
    (hsize : 2*s ≤ Fintype.card I) (z : G) :
    atom v z ≤ central s ^ r := by
  classical
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr
    (show s ≤ (univ : Finset I).card by rw [card_univ]; omega)
  have cu := (mem_powersetCard.mp hU).2
  obtain ⟨V,hV⟩ := powersetCard_nonempty.mpr
    (show s ≤ (univ \ U).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,cu]; omega)
  obtain ⟨inc,cv⟩ := mem_powersetCard.mp hV
  have dis : Disjoint U V :=
    disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp (inc hv)).2 hu)
  let T := (U ∪ V).biUnion S
  have pair : (↑(U ∪ V) : Set I).PairwiseDisjoint S := fun i _ j _ h => hd i j h
  have ct : T.card = (2*s)*r := by
    unfold T
    rw [card_biUnion pair,
      sum_const_nat (m := r) (fun i _ => (hs i).1),card_union_of_disjoint dis,cu,cv,two_mul]
  have sym (A : Finset I) :
      rev (∏ i ∈ A, ∏ j ∈ S i, step (v j)) = ∏ i ∈ A, ∏ j ∈ S i, step (v j) := by
    rw [map_prod]
    exact prod_congr rfl fun i _ => invariant (S i) v
  have bound (w : G) :
      (∏ j ∈ T, step (v j)).coeff w ≤ (Nat.centralBinom s : ℝ)^r := by
    unfold T
    rw [prod_biUnion pair,prod_union dis]
    linarith only [paired (sym U) (sym V) w, halfBound v S hs U cu,halfBound v S hs V cv]
  let R := (univ : Finset J) \ T
  have total : R.card + 2*s*r = Fintype.card J := by
    unfold R
    rw [← ct,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  unfold atom
  rw [subsetCount,← prod_sdiff (subset_univ T),mul_comm (∏ j ∈ univ \ T, step (v j))]
  apply le_trans (div_le_div_of_nonneg_right (extras _ v R _ bound _) (by positivity))
  apply le_of_eq
  rw [← total,pow_add,mul_div_mul_left _ _ (by positivity),Nat.mul_assoc,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num,central,div_pow,← pow_mul]

theorem central_sq (s : ℕ) : (2*(s:ℝ)+1) * central s ^ 2 ≤ 1 := by
  induction s with
  | zero => norm_num [central,Nat.centralBinom_eq_two_mul_choose]
  | succ s ih =>
    have step : (2*((s:ℝ)+1))*central (s+1) = (2*s+1)*central s := by
      have h : ((s:ℝ)+1) * Nat.centralBinom (s+1) =
          2 * (2*(s:ℝ)+1) * Nat.centralBinom s := by exact_mod_cast Nat.succ_mul_centralBinom_succ s
      unfold central
      rw [pow_succ, ← mul_div_assoc, ← mul_div_assoc, mul_assoc 2, h]
      rw [show (2:ℝ) * (2*(2*s+1)*Nat.centralBinom s) = (2*s+1) * Nat.centralBinom s * 4 by ring]
      exact mul_div_mul_right _ _ (by positivity)
    push_cast
    have hpos : (0:ℝ) < (2*((s:ℝ)+1))^2 := by positivity
    apply le_of_mul_le_mul_left _ hpos
    have e := congrArg (fun x : ℝ => x^2) step
    have eps : 0 ≤ (2*(s:ℝ)+1) * central s ^ 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left ih hpos.le, eps,
      congrArg (fun x : ℝ => (2*((s:ℝ)+1)+1) * x) e]

/-- Lemma 4, without roots or negative powers. The left factor is b^r. -/
theorem disjointBases {b : ℕ} (hb : 1 ≤ b) [Fintype J] [DecidableEq G]
    (v : J → G) (S : Fin b → Finset J)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hs : ∀ i, (S i).card = r ∧ LinearIndependent ℝ (fun j : S i => v j))
    (z : G) : (b:ℝ)^r * atom v z ^ 2 ≤ 1 := by
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let s := b/2
  have h : atom v z ≤ central s ^ r :=
    central_bound v S hd hs (by rw [Fintype.card_fin]; exact Nat.mul_div_le b 2) z
  have bs : (b:ℝ) ≤ 2*s+1 := by
    exact_mod_cast (show b ≤ 2*s+1 by unfold s; omega)
  have u := (mul_le_mul_of_nonneg_right bs (sq_nonneg (central s))).trans (central_sq s)
  have a : 0 ≤ atom v z := by unfold atom; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a h 2)
    (by positivity : 0 ≤ (b:ℝ)^r))
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul, ← mul_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (by positivity) u r

end
end QGT.Atom

open scoped BigOperators

namespace Lemma5

abbrev F2 := ZMod 2

abbrev Point (n : ℕ) := Fin n → F2

def weight {n : ℕ} (v : Point n) : ℕ :=
  (Finset.univ.filter (fun j => v j ≠ 0)).card

def hamming {n : ℕ} (x y : Point n) : ℕ :=
  (Finset.univ.filter (fun j => x j ≠ y j)).card

lemma add_self_eq_zero (z : F2) : z + z = 0 := by
  have h2 : (2 : F2) = 0 := by
    have : CharP F2 2 := inferInstance
    exact CharP.cast_eq_zero F2 2
  calc
    z + z = (2 : F2) * z := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma point_add_self_eq_zero {n : ℕ} (v : Point n) : v + v = 0 := by
  funext j
  exact add_self_eq_zero (v j)

lemma add_eq_zero_iff {x y : F2} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + 0 := by simp
      _ = x + (y + y) := by rw [add_self_eq_zero]
      _ = (x + y) + y := by ring
      _ = y := by rw [h]; simp
  · intro h
    rw [h, add_self_eq_zero]

lemma hamming_eq_weight_add {n : ℕ} (x y : Point n) :
    hamming x y = weight (x + y) := by
  unfold hamming weight
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact not_congr (add_eq_zero_iff (x := x j) (y := y j)).symm

lemma hamming_self {n : ℕ} (x : Point n) : hamming x x = 0 := by
  simp [hamming]

lemma hamming_comm {n : ℕ} (x y : Point n) : hamming x y = hamming y x := by
  unfold hamming
  congr 1
  ext j
  simp [ne_comm]

lemma hamming_triangle {n : ℕ} (x y z : Point n) :
    hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming
  calc
    (Finset.univ.filter (fun j => x j ≠ z j)).card
        ≤ ((Finset.univ.filter (fun j => x j ≠ y j)) ∪
            (Finset.univ.filter (fun j => y j ≠ z j))).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hxy : x j = y j
          · right
            intro hyz
            exact hj (hxy.trans hyz)
          · left
            exact hxy
    _ ≤ (Finset.univ.filter (fun j => x j ≠ y j)).card +
          (Finset.univ.filter (fun j => y j ≠ z j)).card := Finset.card_union_le _ _

lemma hamming_self_eq_zero {n : ℕ} (x y : Point n) (h : hamming x y = 0) : x = y := by
  by_contra hne
  unfold hamming at h
  have : (Finset.univ.filter (fun j => x j ≠ y j)).Nonempty := by
    by_contra hempty
    apply hne
    funext j
    by_contra hne'
    exact hempty ⟨j, by simp [hne']⟩
  have hpos : 0 < (Finset.univ.filter (fun j => x j ≠ y j)).card :=
    Finset.card_pos.mpr this
  omega

def affSpan {n k : ℕ} (x : Fin (k + 1) → Point n) : Finset (Point n) :=
  Finset.univ.image (fun c : Fin k → F2 =>
    x 0 + ∑ i : Fin k, c i • (x i.succ + x 0))

lemma affSpan_card_le {n k : ℕ} (x : Fin (k + 1) → Point n) :
    (affSpan x).card ≤ 2 ^ k := by
  calc
    (affSpan x).card ≤ (Finset.univ : Finset (Fin k → F2)).card := Finset.card_image_le
    _ = 2 ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

def near (A S : Finset (Point n)) (D : ℕ) : Finset (Point n) :=
  A.filter (fun x => ∃ s ∈ S, hamming x s ≤ D)

lemma near_card_le {n D : ℕ} {A : Finset (Point n)}
    (hcode : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * D < hamming x y)
    (S : Finset (Point n)) :
    (near A S D).card ≤ S.card := by
  classical
  let B := near A S D
  let center : B → Point n :=
    fun x => Classical.choose (Finset.mem_filter.mp x.2).2
  have center_mem : ∀ x : B, center x ∈ S :=
    fun x => (Classical.choose_spec (Finset.mem_filter.mp x.2).2).1
  have center_dist : ∀ x : B, hamming x.1 (center x) ≤ D :=
    fun x => (Classical.choose_spec (Finset.mem_filter.mp x.2).2).2
  let f : B → S := fun x => ⟨center x, center_mem x⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hc : center x = center y := by
      simpa [f] using congrArg (fun z : S => z.1) hxy
    apply Subtype.ext
    by_contra hne
    have hx : x.1 ∈ A := (Finset.mem_filter.mp x.2).1
    have hy : y.1 ∈ A := (Finset.mem_filter.mp y.2).1
    have htri : hamming x.1 y.1 ≤ 2 * D := by
      calc
        hamming x.1 y.1 ≤ hamming x.1 (center x) + hamming (center x) y.1 :=
          hamming_triangle _ _ _
        _ = hamming x.1 (center x) + hamming y.1 (center y) := by
          rw [hc, hamming_comm (center y) y.1]
        _ ≤ D + D := Nat.add_le_add (center_dist x) (center_dist y)
        _ = 2 * D := by ring
    have hgt := hcode x.1 hx y.1 hy hne
    omega
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa [B] using hcard

lemma x_zero_mem_affSpan {n k : ℕ} (x : Fin (k + 1) → Point n) :
    x 0 ∈ affSpan x := by
  unfold affSpan
  refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
  simp

lemma x_succ_mem_affSpan {n k : ℕ} (x : Fin (k + 1) → Point n) (i : Fin k) :
    x i.succ ∈ affSpan x := by
  unfold affSpan
  refine Finset.mem_image.mpr
    ⟨fun j : Fin k => if j = i then (1 : F2) else 0, Finset.mem_univ _, ?_⟩
  have hsum : (∑ j : Fin k, (if j = i then (1 : F2) else 0) • (x j.succ + x 0))
      = x i.succ + x 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  calc
    x 0 + (x i.succ + x 0) = (x 0 + x 0) + x i.succ := by ring
    _ = 0 + x i.succ := by rw [point_add_self_eq_zero (x 0)]
    _ = x i.succ := by simp

lemma F2_eq_one_of_ne_zero {z : F2} (hz : z ≠ 0) : z = 1 := by
  have hval : z.val ≠ 0 := by
    intro h
    exact hz ((ZMod.val_eq_zero z).mp h)
  have hlt : z.val < 2 := ZMod.val_lt z
  have hone : z.val = 1 := by omega
  exact ZMod.val_injective 2 (by rw [hone, ZMod.val_one 2])

def diff {n k : ℕ} (x : Fin (k + 1) → Point n) (i : Fin k) : Point n :=
  x i.succ + x 0

def good {n : ℕ} (D : ℕ) {k : ℕ} (x : Fin (k + 1) → Point n) : Prop :=
  ∀ a : Fin k → F2, a ≠ 0 → D < weight (∑ i : Fin k, a i • diff x i)

lemma snoc_zero_apply {n k : ℕ} (x : Fin (k + 1) → Point n) (y : Point n) :
    (Fin.snoc x y : Fin (k + 2) → Point n) 0 = x 0 := by
  simp

lemma diff_snoc_castSucc {n k : ℕ} (x : Fin (k + 1) → Point n) (y : Point n)
    (i : Fin k) :
    diff (Fin.snoc x y) i.castSucc = diff x i := by
  unfold diff
  rw [Fin.succ_castSucc, Fin.snoc_castSucc, snoc_zero_apply]

lemma diff_snoc_last {n k : ℕ} (x : Fin (k + 1) → Point n) (y : Point n) :
    diff (Fin.snoc x y) (Fin.last k) = y + x 0 := by
  unfold diff
  rw [Fin.succ_last, Fin.snoc_last, snoc_zero_apply]

lemma x_mem_affSpan {n k : ℕ} (x : Fin (k + 1) → Point n) (i : Fin (k + 1)) :
    x i ∈ affSpan x := by
  refine Fin.cases ?_ ?_ i
  · exact x_zero_mem_affSpan x
  · intro j
    exact x_succ_mem_affSpan x j

lemma good_snoc {n D k : ℕ} {x : Fin (k + 1) → Point n} {y : Point n}
    (hgood : good D x)
    (hy_far : ∀ s ∈ affSpan x, D < hamming y s) :
    good D (Fin.snoc x y) := by
  intro a ha
  let aold : Fin k → F2 := fun i => a i.castSucc
  have hdiff_eq : ∀ i : Fin k, diff (Fin.snoc x y) i.castSucc = diff x i :=
    fun i => diff_snoc_castSucc x y i
  by_cases hlast : a (Fin.last k) = 0
  · have haold : aold ≠ 0 := by
      intro haold0
      apply ha
      funext i
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · have h0 := congrFun haold0 j
        simpa [aold] using h0
      · exact hlast
    have hsum : ∑ i : Fin (k + 1), a i • diff (Fin.snoc x y) i
        = ∑ i : Fin k, aold i • diff x i := by
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, zero_smul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [hdiff_eq i]
    rw [hsum]
    exact hgood aold haold
  · have hlast_one : a (Fin.last k) = 1 := F2_eq_one_of_ne_zero hlast
    let d : Point n := ∑ i : Fin k, aold i • diff x i
    let s : Point n := x 0 + d
    have hs_mem : s ∈ affSpan x := by
      unfold affSpan
      refine Finset.mem_image.mpr ⟨aold, Finset.mem_univ _, ?_⟩
      rfl
    have hy := hy_far s hs_mem
    have hsum : ∑ i : Fin (k + 1), a i • diff (Fin.snoc x y) i = y + s := by
      rw [Fin.sum_univ_castSucc]
      have hsumold : (∑ i : Fin k, a i.castSucc • diff (Fin.snoc x y) i.castSucc)
          = d := by
        simp only [d, aold]
        apply Finset.sum_congr rfl
        intro i _
        rw [hdiff_eq i]
      rw [hsumold, diff_snoc_last, hlast_one]
      simp only [one_smul, s]
      rw [add_comm d (y + x 0), add_assoc]
    rw [hsum, ← hamming_eq_weight_add]
    exact hy

lemma exists_good_seq {n D r : ℕ} {A : Finset (Point n)}
    (hr : 1 ≤ r) (hrD : r ≤ D)
    (hcode : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * D < hamming x y)
    (hcard : 2 ^ (r - 1) < A.card) :
    ∃ x : Fin (r + 1) → Point n,
      (∀ i, x i ∈ A) ∧ Function.Injective x ∧ good D x := by
  have hmain : ∀ k, k ≤ r → ∃ x : Fin (k + 1) → Point n,
      (∀ i, x i ∈ A) ∧ Function.Injective x ∧ good D x := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hApos : 0 < A.card := by
          have hpos : 0 < 2 ^ (r - 1) := Nat.pow_pos (by norm_num)
          omega
        obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hApos
        refine ⟨fun _ => a0, ?_, ?_, ?_⟩
        · intro i
          exact ha0
        · intro i j hij
          apply Fin.ext
          omega
        · intro a ha
          have ha0 : a = 0 := by
            funext i
            exact Fin.elim0 i
          exact (ha ha0).elim
    | succ k ih =>
        intro hk
        have hk' : k ≤ r := by omega
        obtain ⟨x, hmem, hinj, hgood⟩ := ih hk'
        have hk_le : k ≤ r - 1 := by omega
        have hpow_le : 2 ^ k ≤ 2 ^ (r - 1) :=
          Nat.pow_le_pow_right (by norm_num : 2 > 0) hk_le
        have hS : (affSpan x).card ≤ 2 ^ k := affSpan_card_le x
        have hnear_lt : (near A (affSpan x) D).card < A.card := by
          calc
            (near A (affSpan x) D).card ≤ (affSpan x).card :=
              near_card_le hcode (affSpan x)
            _ ≤ 2 ^ k := hS
            _ ≤ 2 ^ (r - 1) := hpow_le
            _ < A.card := hcard
        have hnotsub : ¬ A ⊆ near A (affSpan x) D := by
          intro hsub
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨y, hyA, hyNot⟩ := Finset.not_subset.mp hnotsub
        have hy_far : ∀ s ∈ affSpan x, D < hamming y s := by
          intro s hs
          by_contra hle
          have hle' : hamming y s ≤ D := Nat.le_of_not_gt hle
          exact hyNot (Finset.mem_filter.mpr ⟨hyA, ⟨s, hs, hle'⟩⟩)
        have hy_ne : ∀ i : Fin (k + 1), y ≠ x i := by
          intro i h
          have hxa : x i ∈ affSpan x := x_mem_affSpan x i
          have hfar := hy_far (x i) hxa
          have hzero : hamming (x i) (x i) = 0 := hamming_self (x i)
          rw [h] at hfar
          omega
        refine ⟨Fin.snoc x y, ?_, ?_, good_snoc hgood hy_far⟩
        · intro i
          obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · simpa using hmem j
          · simpa using hyA
        · intro i j hij
          obtain ⟨i', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · obtain ⟨j', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
            · have hxij : x i' = x j' := by simpa using hij
              have : i' = j' := hinj hxij
              rw [this]
            · have hcontr : y = x i' := by simpa using hij.symm
              exact (hy_ne i' hcontr).elim
          · obtain ⟨j', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
            · have hcontr : y = x j' := by simpa using hij
              exact (hy_ne j' hcontr).elim
            · rfl
  exact hmain r le_rfl

lemma exists_independent_columns {r : ℕ} {ν : Type*} [Fintype ν] [DecidableEq ν]
    (A : Matrix (Fin r) ν F2) (hli : LinearIndependent F2 A.row) :
    ∃ s : Finset ν, s.card = r ∧
      LinearIndependent F2 (fun j : s => A.col (j : ν)) := by
  classical
  have hrank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h := finrank_span_eq_card hli
    simpa using h
  let t : Set (Fin r → F2) := Set.range A.col
  have hfin_t : t.Finite := Set.finite_range A.col
  have hfinrank_t : Module.finrank F2 (Submodule.span F2 t) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols A, hrank]
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent F2 t
  have hfin_b : b.Finite := hfin_t.subset hb_sub
  let : Fintype b := hfin_b.fintype
  have hrange : Set.range (Subtype.val : b → (Fin r → F2)) = b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hb_card : Fintype.card b = r := by
    have hspan_eq : Module.finrank F2 (Submodule.span F2 b) = Fintype.card b := by
      have h := finrank_span_eq_card hb_li
      rw [hrange] at h
      exact h
    rw [hb_span] at hspan_eq
    rw [← hspan_eq]
    exact hfinrank_t
  let g : b → ν := fun x => Classical.choose (hb_sub x.2)
  have hg_spec : ∀ x : b, A.col (g x) = x.1 :=
    fun x => Classical.choose_spec (hb_sub x.2)
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    calc
      x.1 = A.col (g x) := (hg_spec x).symm
      _ = A.col (g y) := by rw [hxy]
      _ = y.1 := hg_spec y
  let s : Finset ν := Finset.univ.image g
  have hs_card : s.card = r := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, hb_card]
  let e : b → s := fun x => ⟨g x, by simp [s]⟩
  have he_inj : Function.Injective e := by
    intro x y hx
    apply hg_inj
    simpa [e] using congrArg Subtype.val hx
  have he_surj : Function.Surjective e := by
    intro j
    obtain ⟨x, -, hxg⟩ := Finset.mem_image.mp j.2
    exact ⟨x, by apply Subtype.ext; simpa [e] using hxg⟩
  let e_equiv : b ≃ s := Equiv.ofBijective e ⟨he_inj, he_surj⟩
  have hli_s : LinearIndependent F2 (fun j : s => A.col (j : ν)) := by
    have hli_b : LinearIndependent F2 (fun x : b => A.col (g x)) := by
      have hfun : (fun x : b => A.col (g x)) = (fun x : b => (x : Fin r → F2)) := by
        funext x
        exact hg_spec x
      rw [hfun]
      exact hb_li
    have hcomp := hli_b.comp e_equiv.symm e_equiv.symm.injective
    have hval : ∀ j : s, g (e_equiv.symm j) = j.1 := by
      intro j
      have h := congrArg Subtype.val (e_equiv.apply_symm_apply j)
      exact h
    have hfun : (fun j : s => A.col (j : ν))
        = ((fun x : b => A.col (g x)) ∘ e_equiv.symm) := by
      funext j
      simp only [Function.comp_apply]
      rw [hval j]
    rw [hfun]
    exact hcomp
  exact ⟨s, hs_card, hli_s⟩

lemma row_independent_after_delete {n r D : ℕ} {v : Fin r → Point n}
    (hrob : ∀ a : Fin r → F2, a ≠ 0 → D < weight (∑ i : Fin r, a i • v i))
    {T : Finset (Fin n)} (hT : T.card ≤ D) :
    LinearIndependent F2 (fun i : Fin r => fun j : {j : Fin n // j ∉ T} => v i j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hgi
  have hgne : g ≠ 0 := by
    intro hg0
    exact hgi (by simp [hg0])
  have hgt := hrob g hgne
  have hsupp : (Finset.univ.filter
      (fun j : Fin n => (∑ t : Fin r, g t • v t) j ≠ 0)) ⊆ T := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjT
    apply hj
    have h := congrFun hg ⟨j, hjT⟩
    simpa [Finset.sum_apply] using h
  have hle : weight (∑ t : Fin r, g t • v t) ≤ T.card := by
    unfold weight
    exact Finset.card_le_card hsupp
  omega

lemma linearIndependent_columns_image {r n : ℕ} {A : Matrix (Fin r) (Fin n) F2}
    {ι : Type*} {f : ι → Fin n} (hf : Function.Injective f) {s : Finset ι}
    (h : LinearIndependent F2 (fun j : s => A.col (f j))) :
    LinearIndependent F2 (fun j : (s.image f) => A.col j) := by
  classical
  let t : Finset (Fin n) := s.image f
  let e : s → t := fun x =>
    ⟨f x, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  have he_inj : Function.Injective e := by
    intro x y hx
    apply Subtype.ext
    apply hf
    simpa [e] using congrArg Subtype.val hx
  have he_surj : Function.Surjective e := by
    intro j
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp j.2
    exact ⟨⟨x, hx⟩, by apply Subtype.ext; simpa [e] using hfx⟩
  let e_equiv : s ≃ t := Equiv.ofBijective e ⟨he_inj, he_surj⟩
  have hcomp := h.comp e_equiv.symm e_equiv.symm.injective
  have hval : ∀ j : t, f (e_equiv.symm j) = j.1 := by
    intro j
    have hj := congrArg Subtype.val (e_equiv.apply_symm_apply j)
    exact hj
  have hfun : (fun j : t => A.col (j : Fin n))
      = ((fun x : s => A.col (f x)) ∘ e_equiv.symm) := by
    funext j
    simp only [Function.comp_apply]
    rw [hval j]
  rw [hfun]
  exact hcomp

lemma exists_basis_avoiding {r n D : ℕ} (A : Matrix (Fin r) (Fin n) F2)
    (hrob : ∀ a : Fin r → F2, a ≠ 0 →
      D < weight (∑ i : Fin r, a i • A.row i))
    {T : Finset (Fin n)} (hT : T.card ≤ D) :
    ∃ S : Finset (Fin n), S.card = r ∧ Disjoint S T ∧
      LinearIndependent F2 (fun j : S => A.col (j : Fin n)) := by
  classical
  let AT : Matrix (Fin r) {j : Fin n // j ∉ T} F2 := fun i j => A i j.1
  have hliT : LinearIndependent F2 AT.row := by
    have h := row_independent_after_delete (v := fun i : Fin r => A.row i) hrob hT
    simpa [AT, Matrix.row] using h
  obtain ⟨s, hs_card, hs_ind⟩ := exists_independent_columns AT hliT
  let S : Finset (Fin n) := s.image (fun j : {j : Fin n // j ∉ T} => (j.1 : Fin n))
  have hf_inj : Function.Injective
      (fun j : {j : Fin n // j ∉ T} => (j.1 : Fin n)) :=
    fun _ _ h => Subtype.ext h
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hf_inj, hs_card]
  have hS_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact j.2 hxT
  have hs_ind_orig : LinearIndependent F2
      (fun j : s => A.col (j.1 : Fin n)) := by
    convert hs_ind using 1
    ext j i
    rfl
  have hS_ind : LinearIndependent F2 (fun j : S => A.col (j : Fin n)) := by
    have h := linearIndependent_columns_image (A := A)
      (f := fun j : {j : Fin n // j ∉ T} => (j.1 : Fin n)) hf_inj
      (s := s) hs_ind_orig
    simpa [S] using h
  exact ⟨S, hS_card, hS_disj, hS_ind⟩

lemma exists_disjoint_bases {r n D b : ℕ} (A : Matrix (Fin r) (Fin n) F2)
    (hrob : ∀ a : Fin r → F2, a ≠ 0 →
      D < weight (∑ i : Fin r, a i • A.row i))
    (hb : b * r ≤ D) :
    ∃ bases : Fin b → Finset (Fin n),
      (∀ t, (bases t).card = r ∧
        LinearIndependent F2 (fun j : bases t => A.col (j : Fin n))) ∧
      (∀ t u, t ≠ u → Disjoint (bases t) (bases u)) := by
  classical
  have main : ∀ k, k ≤ b → ∃ f : Fin k → Finset (Fin n),
      ∃ T : Finset (Fin n),
        (∀ t, (f t).card = r ∧
          LinearIndependent F2 (fun j : f t => A.col (j : Fin n)) ∧ f t ⊆ T) ∧
        (∀ t u, t ≠ u → Disjoint (f t) (f u)) ∧
        T.card = k * r := by
    intro k
    induction k with
    | zero =>
        intro hk
        refine ⟨fun i => Fin.elim0 i, ∅, ?_, ?_, ?_⟩
        · intro t
          exact Fin.elim0 t
        · intro t
          exact Fin.elim0 t
        · simp
    | succ k ih =>
        intro hk
        have hk' : k ≤ b := by omega
        obtain ⟨f, T, hprop, hpairs, hTcard⟩ := ih hk'
        have hTle : T.card ≤ D := by
          have hkb : k ≤ b := by omega
          have hmul : k * r ≤ b * r := Nat.mul_le_mul_right r hkb
          omega
        obtain ⟨S, hScard, hSdisj, hSind⟩ := exists_basis_avoiding A hrob hTle
        let f' : Fin (k + 1) → Finset (Fin n) := Fin.snoc f S
        let T' : Finset (Fin n) := T ∪ S
        refine ⟨f', T', ?_, ?_, ?_⟩
        · intro t
          obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last t
          · dsimp only [f']
            rw [Fin.snoc_castSucc]
            obtain ⟨hcard, hind, hsub⟩ := hprop i
            exact ⟨hcard, hind, hsub.trans Finset.subset_union_left⟩
          · dsimp only [f', T']
            rw [Fin.snoc_last]
            exact ⟨hScard, hSind, Finset.subset_union_right⟩
        · intro t u htu
          obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last t
          · obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last u
            · simp only [f', Fin.snoc_castSucc]
              apply hpairs i j
              intro hij
              apply htu
              rw [hij]
            · simp only [f', Fin.snoc_castSucc, Fin.snoc_last]
              have hsub : f i ⊆ T := (hprop i).2.2
              exact (Finset.disjoint_of_subset_right hsub hSdisj).symm
          · obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last u
            · simp only [f', Fin.snoc_castSucc, Fin.snoc_last]
              have hsub : f j ⊆ T := (hprop j).2.2
              exact Finset.disjoint_of_subset_right hsub hSdisj
            · exact (htu rfl).elim
        · simp only [T']
          rw [Finset.card_union_of_disjoint hSdisj.symm, hTcard, hScard]
          ring
  obtain ⟨f, T, hprop, hpairs, hTcard⟩ := main b le_rfl
  exact ⟨f, fun t => ⟨(hprop t).1, (hprop t).2.1⟩, hpairs⟩

lemma det_ne_zero_of_columns_independent {r : ℕ}
    {B : Matrix (Fin r) (Fin r) F2}
    (h : LinearIndependent F2 B.col) : B.det ≠ 0 := by
  have hunit : IsUnit B := (Matrix.linearIndependent_col_iff_isUnit).mp h
  have hdetunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hunit
  exact isUnit_iff_ne_zero.mp hdetunit

def bitInt (z : F2) : ℤ := if z = 0 then 0 else 1

lemma bitInt_cast (z : F2) : ((bitInt z : ℤ) : F2) = z := by
  by_cases hz : z = 0
  · simp [bitInt, hz]
  · have hz1 : z = 1 := F2_eq_one_of_ne_zero hz
    simp [bitInt, hz1]

lemma F2_sub_eq_add (a b : F2) : a - b = a + b := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

def modMatrix {n r : ℕ} (x : Fin (r + 1) → Point n) : Matrix (Fin r) (Fin n) F2 :=
  fun i j => diff x i j

def intMatrix {n r : ℕ} (x : Fin (r + 1) → Point n) : Matrix (Fin r) (Fin n) ℤ :=
  fun i j => bitInt (x i.succ j) - bitInt (x 0 j)

lemma modMatrix_row {n r : ℕ} (x : Fin (r + 1) → Point n) (i : Fin r) :
    (modMatrix x).row i = diff x i := rfl

lemma good_modMatrix_robust {n D r : ℕ} {x : Fin (r + 1) → Point n}
    (hgood : good D x) :
    ∀ a : Fin r → F2, a ≠ 0 →
      D < weight (∑ i : Fin r, a i • (modMatrix x).row i) := by
  intro a ha
  simpa [modMatrix_row] using hgood a ha

lemma intMatrix_map_zmod {n r : ℕ} (x : Fin (r + 1) → Point n) :
    (intMatrix x).map (Int.castRingHom F2) = modMatrix x := by
  ext i j
  simp [intMatrix, modMatrix, diff, bitInt_cast, F2_sub_eq_add]

end Lemma5

/- A nonsingular binary minor has odd integer determinant, hence full real rank. -/
namespace Lemma5
theorem disjointRealBases {n D r : ℕ} {A : Finset (Point n)}
    (hr : 1 ≤ r) (hrD : r ≤ D)
    (hcode : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * D < hamming x y)
    (hcard : 2 ^ (r - 1) < A.card) :
    ∃ x : Fin (r+1) → Point n, (∀ i, x i ∈ A) ∧ Function.Injective x ∧
      ∃ S : Fin (D/r) → Finset (Fin n),
        (∀ t u, t ≠ u → Disjoint (S t) (S u)) ∧
        (∀ t, (S t).card = r ∧ LinearIndependent ℝ
          (fun j : S t => fun i : Fin r => ((intMatrix x i j : ℤ) : ℝ))) := by
  obtain ⟨x,hx,inj,good⟩ := exists_good_seq hr hrD hcode hcard
  obtain ⟨S,hs,dis⟩ := exists_disjoint_bases (modMatrix x)
    (good_modMatrix_robust good) (show D/r * r ≤ D from (Nat.le_div_iff_mul_le hr).mp le_rfl)
  refine ⟨x,hx,inj,S,dis,?_⟩
  intro t
  obtain ⟨card,lin⟩ := hs t
  refine ⟨card,?_⟩
  let e : Fin r ≃ S t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])).symm
  let B : Matrix (Fin r) (Fin r) ℤ := fun i j => intMatrix x i (e j).val
  have m : LinearIndependent F2 (B.map (Int.castRingHom F2)).col := by
    have l := lin.comp e e.injective
    change LinearIndependent F2 (fun j : Fin r => (modMatrix x).col (e j).val) at l
    rw [← intMatrix_map_zmod] at l
    exact l
  have hn := det_ne_zero_of_columns_independent m
  have bn : B.det ≠ 0 := by
    intro hz
    apply hn
    exact (RingHom.map_det (Int.castRingHom F2) B).symm.trans (by rw [hz,map_zero])
  have real : LinearIndependent ℝ (B.map (Int.castRingHom ℝ)).col := by
    apply (Matrix.linearIndependent_col_iff_isUnit).mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have hcast : (B.det : ℝ) ≠ 0 := by exact_mod_cast bn
    intro hz
    exact hcast ((RingHom.map_det (Int.castRingHom ℝ) B).trans hz)
  have undo := real.comp e.symm e.symm.injective
  have eq : (B.map (Int.castRingHom ℝ)).col ∘ e.symm =
      (fun j : S t => fun i : Fin r => ((intMatrix x i j : ℤ) : ℝ)) := by
    funext j i
    change (Int.castRingHom ℝ) (intMatrix x i (e (e.symm j)).val) = _
    rw [e.apply_symm_apply]
    rfl
  rw [eq] at undo
  exact undo

end Lemma5

namespace QGT.Batch
open Finset Lemma5 QGT.Atom
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α]

def exchange (x y : Finset α) := (x \ y).card

omit [Fintype α] in
theorem eq_exchange {x y : Finset α} (h : x.card = y.card) :
    (y \ x).card = (x \ y).card := by
  rw [card_sdiff, card_sdiff, inter_comm, h]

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

variable {n k q r D : ℕ}
abbrev Row (n : ℕ) := Finset (Fin n)
def supp (x : Point n) := univ.filter (fun j => x j ≠ 0)
def read (x : Point n) (U : Row n) := readRow U (supp x)
def batch (M : MatrixRows (Fin n) q) (x : Point n) := answers M (supp x)
def fiber (A : Finset (Point n)) (M : MatrixRows (Fin n) q) (y : Fin q → ℕ) :=
  A.filter (fun x => batch M x = y)

theorem bit_sum (x : Point n) (U : Row n) :
    (∑ j ∈ U, (bitInt (x j) : ℝ)) = (read x U : ℝ) := by
  have e : U.filter (fun j => x j ≠ 0) = U ∩ supp x := by ext; simp [supp]
  unfold read readRow
  rw [← e,← sum_boole]
  apply sum_congr rfl
  intro j _
  by_cases h : x j = 0 <;> simp [bitInt,h]

def col (x : Fin (r+1) → Point n) (j : Fin n) (i : Fin r) : ℝ :=
  (intMatrix x i j : ℝ)

def rich (D : ℕ) (x : Fin (r+1) → Point n) :=
  ∃ S : Fin (D/r) → Finset (Fin n),
    (∀ t u, t ≠ u → Disjoint (S t) (S u)) ∧
    (∀ t, (S t).card = r ∧ LinearIndependent ℝ (fun j : S t => col x j))

theorem bit_zero (x : Fin (r+1) → Point n) (U : Row n)
    (h : ∀ i : Fin r, read (x i.succ) U = read (x 0) U) :
    ∑ j ∈ U, col x j = 0 := by
  funext i
  rw [Finset.sum_apply]
  simp only [col,intMatrix,Int.cast_sub, sum_sub_distrib,
    bit_sum,h i,sub_self,Pi.zero_apply]

def mass {X : Type} [Fintype X] (s : Finset X) := (s.card : ℝ) / Fintype.card X

def vanish (x : Fin (r+1) → Point n) :=
  (univ : Finset (Row n)).filter fun U => ∑ j ∈ U, col x j = 0

theorem rowMass (x : Fin (r+1) → Point n) (hr : 1 ≤ r) (hd : r ≤ D)
    (hx : rich D x) :
    mass (vanish x) ≤ central (D/r/2) ^ r := by
  classical
  have e : 1 ≤ D/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hd)
  let : Nonempty (Fin (D/r)) := ⟨⟨0,e⟩⟩
  obtain ⟨S,hdis,hs⟩ := hx
  have h := central_bound (s := D/r/2) (col x) S hdis hs
    (by rw [Fintype.card_fin]; exact Nat.mul_div_le _ _) 0
  have pset : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  unfold atom at h
  rw [pset] at h
  unfold mass vanish Row
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact h

def rows (q : ℕ) (s : Finset (Row n)) := Fintype.piFinset (fun _ : Fin q => s)

theorem rows_mass (s : Finset (Row n)) (q : ℕ) :
    mass (rows q s) = (mass s)^q := by
  rw [rows,mass,Fintype.card_piFinset_const,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_pow,mass,div_pow]

theorem small_fiber_or_bad (A : Finset (Point n)) (M : MatrixRows (Fin n) q)
    (y : Fin q → ℕ) (hr : 1 ≤ r) (hd : r ≤ D)
    (far : ∀ x ∈ fiber A M y, ∀ z ∈ fiber A M y, x ≠ z → 2*D < hamming x z)
    (large : 2^(r-1) < (fiber A M y).card) :
    ∃ x : Fin (r+1) → Point n, (∀ i, x i ∈ A) ∧ rich D x ∧ M ∈ rows q (vanish x) := by
  obtain ⟨x,hx,_,S,dis,hs⟩ := disjointRealBases hr hd far large
  refine ⟨x, fun i => (mem_filter.mp (hx i)).1, ⟨S,dis,hs⟩, Fintype.mem_piFinset.mpr ?_⟩
  intro t
  apply mem_filter.mpr
  refine ⟨mem_univ _,bit_zero x (M t) ?_⟩
  intro i
  exact congrFun (((mem_filter.mp (hx i.succ)).2).trans (mem_filter.mp (hx 0)).2.symm) t

theorem unionBound {X Y : Type} [Fintype X] [DecidableEq X] (s : Finset Y)
    (g : Y → Finset X) : mass (s.biUnion g) ≤ ∑ y ∈ s, mass (g y) := by
  unfold mass
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_biUnion_le

theorem avoid {X : Type} [Fintype X] [Nonempty X] (s : Finset X) (h : mass s < 1) :
    ∃ x, x ∉ s := by
  classical
  by_contra! hh
  have he : s = univ := eq_univ_of_forall hh
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mass,he,card_univ,div_self hp.ne'] at h
  exact lt_irrefl _ h

def allTuples (A : Finset (Point n)) (r : ℕ) := Fintype.piFinset (fun _ : Fin (r+1) => A)

open Classical in
def manyBad (A : Finset (Point n)) (q D r : ℕ) : Finset (MatrixRows (Fin n) q) :=
  ((allTuples A r).filter (rich D)).biUnion (fun x => rows q (vanish x))

theorem many_mass (A : Finset (Point n)) (q : ℕ) (hr : 1 ≤ r) (hd : r ≤ D) :
    mass (manyBad A q D r) ≤
      (A.card : ℝ)^(r+1) * (central (D/r/2) ^ r)^q := by
  classical
  let B := (central (D/r/2)^r)^q
  let s := (allTuples A r).filter (rich D)
  have small (x) (h : x ∈ s) : mass (rows q (vanish x)) ≤ B := by
    rw [rows_mass]
    exact pow_le_pow_left₀ (by unfold mass; positivity) (rowMass x hr hd (mem_filter.mp h).2) q
  have size : s.card ≤ A.card^(r+1) :=
    (card_filter_le (allTuples A r) _).trans_eq (Fintype.card_piFinset_const _ _)
  apply le_trans (unionBound s _)
  apply le_trans (sum_le_card_nsmul _ _ _ small)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by unfold B central; positivity)

theorem dist (x y : Point n) :
    hamming x y = (supp x \ supp y).card + (supp y \ supp x).card := by
  have e : univ.filter (fun j => x j ≠ y j) = (supp x \ supp y) ∪ (supp y \ supp x) := by
    ext j
    by_cases hx : x j = 0
    · simp [supp,hx,eq_comm]
    by_cases hy : y j = 0
    · simp [supp,hx,hy]
    simp [supp, F2_eq_one_of_ne_zero hx, F2_eq_one_of_ne_zero hy]
  unfold hamming
  rw [e,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1

def capPairs (n j : ℕ) :=
  let s := (univ : Finset (Fin n)).powersetCard j
  (s ×ˢ s).filter (fun p => Disjoint p.1 p.2)

def coll (q : ℕ) (p : Row n × Row n) :=
  (univ : Finset (MatrixRows (Fin n) q)).filter (fun M => answers M p.1 = answers M p.2)

theorem pairMass (n j q : ℕ) :
    mass ((capPairs n j).biUnion (coll q)) ≤ (n.choose j : ℝ)^2 * central j ^ q := by
  have b (w) (h : w ∈ capPairs n j) : mass (coll q w) ≤ central j ^ q := by
    obtain ⟨hh,dis⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hh
    have c1 := (mem_powersetCard.mp h1).2
    have c2 := (mem_powersetCard.mp h2).2
    have z := equalRows q _ _ (c1.trans c2.symm)
    rw [exchange,sdiff_eq_self_of_disjoint dis,c1] at z
    exact z.le
  have size : (capPairs n j).card ≤ (n.choose j)^2 := by
    unfold capPairs
    apply le_trans (card_filter_le _ _)
    rw [card_product,card_powersetCard,card_univ,Fintype.card_fin,sq]
  apply le_trans (unionBound _ _)
  apply le_trans (sum_le_card_nsmul _ _ _ b)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by unfold central; positivity)

def shortBad (n q D : ℕ) :=
  (range D).biUnion (fun i => (capPairs n (i+1)).biUnion (coll q))

def shortBound (n q D : ℕ) :=
  ∑ i ∈ range D, (n.choose (i+1):ℝ)^2 * central (i+1)^q

theorem short_mass (n q D : ℕ) : mass (shortBad n q D) ≤ shortBound n q D :=
  (unionBound (range D) (fun i => (capPairs n (i+1)).biUnion (coll q))).trans
    (sum_le_sum fun i _ => pairMass n (i+1) q)

theorem far_first {M : MatrixRows (Fin n) q} (hM : M ∉ shortBad n q D)
    {x z : Point n} (hw : weight x = weight z) (ne : x ≠ z)
    (eq : batch M x = batch M z) : 2*D < hamming x z := by
  have he := eq_exchange (x := supp x) (y := supp z) hw
  have hd := dist x z
  have hn : hamming x z ≠ 0 := fun h => ne (hamming_self_eq_zero x z h)
  by_contra! ht
  let j := (supp x \ supp z).card
  have hj : j-1+1 = j := by unfold j; omega
  refine hM (mem_biUnion.mpr ⟨j-1,mem_range.mpr (by unfold j; omega),?_⟩)
  rw [hj]
  refine mem_biUnion.mpr ⟨(supp x \ supp z,supp z \ supp x),?_,?_⟩
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      mem_powersetCard.mpr ⟨subset_univ _,he⟩⟩,?_⟩
    exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_sdiff.mp t).1
  · refine mem_filter.mpr ⟨mem_univ _,funext fun i => ?_⟩
    exact (reduceRow _ _ (M i)).mp (congrFun eq i)

def firstBound (n q D r N : ℕ) :=
  shortBound n q D + (N:ℝ)^(r+1) * (central (D/r/2)^r)^q

theorem first_stage (A : Finset (Point n)) (hw : ∀ x ∈ A, weight x = k)
    (hr : 1 ≤ r) (hd : r ≤ D) (hs : firstBound n q D r A.card < 1) :
    ∃ M : MatrixRows (Fin n) q, ∀ y,
       (∀ x ∈ fiber A M y, ∀ z ∈ fiber A M y, x ≠ z → 2*D < hamming x z) ∧
       (fiber A M y).card ≤ 2^(r-1) := by
  classical
  have hu : mass (shortBad n q D ∪ manyBad A q D r) ≤
      mass (shortBad n q D) + mass (manyBad A q D r) := by
    unfold mass
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast card_union_le _ _
  obtain ⟨M,hM⟩ := avoid _ (lt_of_le_of_lt
    (hu.trans (add_le_add (short_mass n q D) (many_mass A q hr hd))) hs)
  have hf (y) : ∀ x ∈ fiber A M y, ∀ z ∈ fiber A M y, x ≠ z → 2*D < hamming x z := by
    intro x hx z hz ne
    obtain ⟨ax,ex⟩ := mem_filter.mp hx
    obtain ⟨az,ez⟩ := mem_filter.mp hz
    exact far_first (fun h => hM (mem_union_left _ h)) ((hw x ax).trans (hw z az).symm)
      ne (ex.trans ez.symm)
  refine ⟨M,fun y => ⟨hf y,?_⟩⟩
  by_contra! hl
  obtain ⟨x,ax,richx,bad⟩ := small_fiber_or_bad A M y hr hd (hf y) hl
  exact hM (mem_union_right _ (mem_biUnion.mpr
    ⟨x,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ax,richx⟩,bad⟩))

/-- A fixed row distinguishes every pair in a small, separated answer class. -/
theorem last_row (F : Finset (Point n)) (K : ℕ) (hw : ∀ x ∈ F, weight x = k)
    (far : ∀ x ∈ F, ∀ z ∈ F, x ≠ z → 2*D < hamming x z)
    (size : F.card ≤ K) (gap : (K^2+1)^2 ≤ D) :
    ∃ U : Row n, ∀ x ∈ F, ∀ z ∈ F, read x U = read z U → x = z := by
  let pairs := (F ×ˢ F).filter fun p => p.1 ≠ p.2
  let bad := fun p : Point n × Point n => coll 1 (supp p.1,supp p.2)
  let B : ℝ := (K:ℝ)^2+1
  have bp : 0 < B := by unfold B; positivity
  have small (w) (h : w ∈ pairs) : mass (bad w) ≤ 1/B := by
    obtain ⟨hp,ne⟩ := mem_filter.mp h
    obtain ⟨ax,az⟩ := mem_product.mp hp
    have he : (supp w.1).card = (supp w.2).card := (hw _ ax).trans (hw _ az).symm
    let j := exchange (supp w.1) (supp w.2)
    have hj : D < j := by
      have ht := far _ ax _ az ne
      rw [dist,eq_exchange he] at ht
      unfold j exchange
      omega
    have eq : mass (bad w) = central j ^ 1 := equalRows 1 _ _ he
    rw [eq,pow_one,le_div_iff₀ bp]
    have bound : B^2 ≤ 2*(j:ℝ)+1 := by
      unfold B
      exact_mod_cast gap.trans (by omega : D ≤ 2*j+1)
    apply (sq_le_sq₀ (mul_nonneg (by unfold central; positivity) bp.le) zero_le_one).mp
    rw [mul_pow,one_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_right bound (sq_nonneg _)).trans (central_sq j)
  have sz : pairs.card ≤ K^2 := by
    apply le_trans (card_filter_le _ _)
    rw [card_product,sq]
    exact Nat.mul_le_mul size size
  have hu : mass (pairs.biUnion bad) < 1 := by
    apply lt_of_le_of_lt ((unionBound pairs bad).trans (sum_le_card_nsmul _ _ _ small))
    rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_iff₀ bp,one_mul]
    exact lt_of_le_of_lt (by exact_mod_cast sz : (pairs.card:ℝ) ≤ (K:ℝ)^2)
      (lt_add_one _)
  obtain ⟨M,hM⟩ := avoid _ hu
  refine ⟨M 0,?_⟩
  intro x hx z hz eq
  by_contra ne
  refine hM (mem_biUnion.mpr ⟨(x,z),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,ne⟩,
    mem_filter.mpr ⟨mem_univ _,?_⟩⟩)
  funext i
  have ei : i = 0 := Subsingleton.elim _ _
  subst i
  exact eq

/-- Finite two-batch zero-error design. The last row is a function of the transcript. -/
theorem twoBatch (A : Finset (Point n)) (hw : ∀ x ∈ A, weight x = k)
    (hr : 1 ≤ r) (hd : r ≤ D) (hs : firstBound n q D r A.card < 1)
    (gap : ((2^(r-1))^2+1)^2 ≤ D) :
    ∃ M : MatrixRows (Fin n) q, ∃ last : (Fin q → ℕ) → Row n,
    ∀ x ∈ A, ∀ z ∈ A, batch M x = batch M z →
      read x (last (batch M x)) = read z (last (batch M z)) → x = z := by
  obtain ⟨M,hM⟩ := first_stage A hw hr hd hs
  have hlast (y : Fin q → ℕ) := last_row (fiber A M y) (2^(r-1)) (k := k)
    (fun x hx => hw x (mem_filter.mp hx).1) (hM y).1 (hM y).2 gap
  choose last h using hlast
  refine ⟨M,last,?_⟩
  intro x hx z hz eq e
  rw [← eq] at e
  exact h (batch M x) x (mem_filter.mpr ⟨hx,rfl⟩) z (mem_filter.mpr ⟨hz,eq.symm⟩) e

open Real Filter Topology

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

theorem nearPair (n k j q : ℕ) (hk : 0 < k) (hn : k ≤ n) (hj : 1 ≤ j)
    (R : ℝ) (hr : 3 * (j:ℝ) * log n ≤ R) :
    (n.choose j : ℝ)^2 * p j^q ≤ exp (R-q*log 2) / k := by
  have np : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  have count : n.choose j * n.choose j * k ≤ n^(3*j) := by
    rw [show 3*j = j+j+j by omega,pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.choose_le_pow _ _)
      (Nat.choose_le_pow _ _))
      (hn.trans (Nat.le_self_pow (by omega) _))
  have b : (n.choose j : ℝ)^2 * (k:ℝ) ≤ exp R := by
    apply le_trans (b := (n:ℝ)^(3*j))
    · rw [sq]; exact_mod_cast count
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

theorem block (n k d : Nat) : d * Nat.choose n k ≤ Nat.choose (n+d) (k+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.choose_succ_succ, Nat.add_comm (Nat.choose (n+d) k)]
    exact Nat.add_le_add ih (Nat.choose_le_choose k (Nat.le_add_right n d))

theorem lowerBinom (k d : Nat) : d^k ≤ Nat.choose (k*d) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ d, Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left d ih) (block (k*d) k d)

theorem populationBound {n k : Nat} (hk : 0 < k) (hn : 2*k ≤ n) :
    ∃ h, n ≤ k*2^h ∧ 2^(k*(h-1)) ≤ Nat.choose n k ∧ 2 ≤ h := by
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
    exact Nat.le_trans (lowerBinom k _) (Nat.choose_le_choose k (Nat.le_trans
      (Nat.mul_le_mul_left k lo) (Nat.mul_div_le n k)))

theorem popLogs (hk : 0 < k) (hn : 2*k ≤ n) (ht : 1 ≤ log (k : ℝ)) :
    (k : ℝ) * log 2 ≤ log (n.choose k : ℝ) ∧
    (k : ℝ) * log (n : ℝ) ≤ (2 / log 2 + 1) * log (k : ℝ) * log (n.choose k : ℝ) := by
  have np : 0 < n := by omega
  obtain ⟨h,nh,ph,hh⟩ := populationBound hk hn
  have ln2 : 0 < log 2 := log_pos one_lt_two
  have q1 : (k : ℝ) * ((h:ℝ)-1) * log 2 ≤ log (n.choose k : ℝ) := by
    have z : (2:ℝ)^(k*(h-1)) ≤ (n.choose k : ℝ) := by exact_mod_cast ph
    have b := log_le_log (by positivity) z
    rw [log_pow, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at b
    exact b
  have q2 : log (n : ℝ) ≤ log (k : ℝ) + (h:ℝ)*log 2 := by
    have z : (n : ℝ) ≤ k * (2:ℝ)^h := by exact_mod_cast nh
    have b := log_le_log (by positivity) z
    rw [log_mul (by positivity) (by positivity),log_pow] at b
    exact b
  have lnsmall : log 2 ≤ (1 : ℝ) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hr : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have kp : (0:ℝ) ≤ k := by positivity
  have low : (k : ℝ)*log 2 ≤ log (n.choose k : ℝ) := by
    linarith only [q1,mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg kp ln2.le)]
  have ka : (k : ℝ) ≤ log (n.choose k : ℝ) / log 2 := (le_div_iff₀ ln2).mpr low
  refine ⟨low, ?_⟩
  have p := lt_of_lt_of_le (mul_pos (by positivity : (0:ℝ) < k) ln2) low
  have f : 2 / log 2 * log (k : ℝ) * log (n.choose k : ℝ) =
      2 * log (k : ℝ) * (log (n.choose k : ℝ) / log 2) := by ring
  linarith only [q1, mul_le_mul_of_nonneg_left q2 kp, f,
    mul_le_mul_of_nonneg_left (lnsmall.trans ht) kp,
    mul_le_mul_of_nonneg_left ka (show 0 ≤ log (k : ℝ) by linarith),
    mul_le_mul_of_nonneg_right ht p.le]

theorem logTwo : 1/2 ≤ log 2 := by
  have e := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at e
  linarith

theorem small_exp : exp (-1) < 1/2 := by
  rw [exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)])

theorem shortSmall {t H : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (ht : 100 ≤ t) (et : log k = t) (eh : log (n.choose k : ℝ) = H)
    (big : 4*t ≤ (k:ℝ)) (ed : D = ⌊(k:ℝ)/t^3⌋₊) (hq : 2*H ≤ q*t) :
    shortBound n q D < 1/2 := by
  have tp : 0 < t := by linarith
  have kp : (0:ℝ) < k := by positivity
  have np : 0 < n := by omega
  obtain ⟨low,high⟩ := popLogs hk hn (by linarith)
  rw [eh] at low
  rw [eh,et] at high
  have hp : 2*t ≤ H := by nlinarith [logTwo]
  have h5 : 2/log 2 + 1 ≤ 5 := by
    have : 2 / log 2 ≤ 4 := (div_le_iff₀ (by linarith [logTwo] : 0 < log 2)).mpr (by linarith [logTwo])
    linarith
  have high' : k*log n ≤ 5*t*H := high.trans (by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right h5 tp.le)
  have bd : (D:ℝ)*t^3 ≤ k := (le_div_iff₀ (by positivity : 0 < t^3)).mp
    (ed ▸ Nat.floor_le (by positivity : 0 ≤ (k:ℝ)/t^3))
  have t3 : 1 ≤ t^3 := one_le_pow₀ (by linarith)
  have dk : (D:ℝ) ≤ k := by nlinarith
  have est (i) (hi : i ∈ range D) :
      (n.choose (i+1) : ℝ)^2 * central (i+1)^q ≤ exp (-1)/k := by
    have jl : ((i+1:ℕ):ℝ) ≤ D := by exact_mod_cast (show i+1 ≤ D from mem_range.mp hi)
    have non : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast np)
    let R := 3 * ((i+1:ℕ):ℝ) * log n
    have eb : R * t^3 ≤ 15 * t * H := by
      have j3 := (mul_le_mul_of_nonneg_right jl (by positivity : 0 ≤ t^3)).trans bd
      unfold R
      linarith only [mul_le_mul_of_nonneg_right j3 non,high']
    have rb : R * t ≤ H/2 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < t^2)
      linarith only [eb,mul_le_mul_of_nonneg_right (show 30*t ≤ t^2 by nlinarith)
        (show 0 ≤ H by linarith)]
    have rwq : R - q*log 2 ≤ -1 := by
      apply le_of_mul_le_mul_right _ tp
      linarith only [rb,hp,hq,mul_le_mul_of_nonneg_left logTwo (by positivity : 0 ≤ (q:ℝ)*t)]
    exact (nearPair n k (i+1) q hk (by omega) (by omega) R le_rfl).trans
      (div_le_div_of_nonneg_right (exp_le_exp.mpr rwq) kp.le)
  apply lt_of_le_of_lt (sum_le_card_nsmul _ _ _ est)
  rw [card_range,nsmul_eq_mul]
  apply lt_of_le_of_lt _ small_exp
  rw [← mul_div_assoc,div_le_iff₀ kp,mul_comm]
  exact mul_le_mul_of_nonneg_left dk (exp_pos _).le

theorem designParams {t : ℝ} (hk : 0 < k) (ht : 100 ≤ t) (et : log k = t)
    (hs : 8 * log t ≤ t) (ed : D = ⌊(k:ℝ)/t^3⌋₊) (er : r = ⌊t/8⌋₊) :
    4*t ≤ (k:ℝ) ∧ 1 ≤ r ∧ r ≤ D ∧ t ≤ 10*(r:ℝ) ∧
    ((2^(r-1))^2+1)^2 ≤ D ∧
    (k:ℝ) ≤ (2*↑(D/r/2)+1)*t^4 := by
  have tp : 0 < t := by linarith
  have ru : (r:ℝ) ≤ t/8 := by rw [er]; exact Nat.floor_le (by positivity)
  have rl : t/8 < (r:ℝ)+1 := by rw [er]; exact Nat.lt_floor_add_one _
  have rp : 1 ≤ r := by exact_mod_cast (by linarith : (1:ℝ) ≤ r)
  let w := exp (t/2)
  have ws : w^2 = (k:ℝ) := by
    unfold w
    rw [sq,← exp_add,add_halves,← et,exp_log (by positivity)]
  have wt : t^4 ≤ w := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    norm_num
    linarith
  have wt' : t ≤ w := le_trans (le_self_pow₀ (by linarith : 1 ≤ t) (by decide : 4 ≠ 0)) wt
  have big : 4*t ≤ (k:ℝ) := by nlinarith
  have de : (k:ℝ) ≤ ((D:ℝ)+1)*t^3 := by
    rw [ed,← div_le_iff₀ (by positivity : 0 < t^3)]
    exact (Nat.lt_floor_add_one _).le
  have dw : 4*w ≤ (D:ℝ) := by
    have w5 : 5*t^3 ≤ w := le_trans (by nlinarith [mul_nonneg (show 0 ≤ t-5 by linarith) (show 0 ≤ t^3 by positivity)] : 5*t^3 ≤ t^4) wt
    have le : 5*w ≤ (D:ℝ)+1 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < t^3)
      linarith only [mul_le_mul_of_nonneg_left w5 (show 0 ≤ w from (exp_pos _).le),ws,de]
    linarith
  have rd : r ≤ D := by exact_mod_cast (by linarith : (r:ℝ) ≤ D)
  refine ⟨big,rp,rd,by linarith,?_,?_⟩
  · have y : (2:ℝ)^(r-1) ≤ exp (t/8) := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [log_pow]
      have l2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      have mr : ((r-1:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have z : 1 ≤ (2:ℝ)^(r-1) := one_le_pow₀ (by norm_num)
    have e : (2*((2:ℝ)^(r-1))^2)^2 ≤ 4*w := by
      rw [mul_pow,← pow_mul]
      have exp4 : exp (t/8) ^ (2*2) = w := by
        rw [← exp_nat_mul]
        unfold w
        congr 1
        push_cast
        ring
      rw [← exp4]
      norm_num
      exact pow_le_pow_left₀ (by positivity) y 4
    have v := (pow_le_pow_left₀ (by positivity : 0 ≤ ((2:ℝ)^(r-1))^2+1)
      (by nlinarith : ((2:ℝ)^(r-1))^2+1 ≤ 2*((2:ℝ)^(r-1))^2) 2).trans (e.trans dw)
    exact_mod_cast v
  · have bn : 1 ≤ D/r := (Nat.le_div_iff_mul_le rp).mpr (by simpa using rd)
    have div : D ≤ 2*(2*(D/r/2)+1)*r := by
      have h1 := Nat.lt_div_mul_add (a := D) rp
      have h2 := Nat.mul_le_mul_right r (by omega : D/r+1 ≤ 2*(2*(D/r/2)+1))
      rw [Nat.add_mul,one_mul] at h2
      omega
    have bound : (D:ℝ) ≤ 2*(2*↑(D/r/2)+1)*r := by exact_mod_cast div
    have pos : (1:ℝ) ≤ D := by exact_mod_cast rp.trans rd
    have ub : (D:ℝ)+1 ≤ (2*↑(D/r/2)+1)*t := by
      linarith only [bound,pos,mul_le_mul_of_nonneg_left ru (by positivity : (0:ℝ) ≤ 2*↑(D/r/2)+1),Nat.cast_nonneg (α := ℝ) D]
    linarith only [de,mul_le_mul_of_nonneg_right ub (by positivity : 0 ≤ t^3)]

theorem manySmall {t H : ℝ} (hk : 0 < k) (ht : 100 ≤ t) (et : log k = t)
    (hl : 10 ≤ log t) (hp : 1 ≤ H) (eh : log (n.choose k : ℝ) = H)
    (hn : k ≤ n) (rl : t ≤ 10*(r:ℝ)) (hq : 2*H ≤ q*(t-6*log t))
    (bk : (k:ℝ) ≤ (2*↑(D/r/2)+1)*t^4) :
    (n.choose k : ℝ)^(r+1) * (central (D/r/2)^r)^q < 1/2 := by
  let s := D/r/2
  let a := (t-4*log t)/2
  have tp : 0 < t := by linarith
  have low : exp (2*a) ≤ 2*(s:ℝ)+1 := by
    unfold a
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← show log (t^4) = 4*log t by rw [log_pow]; norm_num,
      exp_sub,show exp t = (k:ℝ) by rw [← et,exp_log (by positivity)],exp_log (by positivity)]
    exact (div_le_iff₀ (by positivity : 0 < t^4)).mpr bk
  have cp : 0 ≤ central s := by unfold central; positivity
  have cb : central s ≤ exp (-a) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    apply (sq_le_sq₀ (mul_nonneg cp (exp_pos _).le) zero_le_one).mp
    rw [mul_pow,one_pow,sq (exp a),← exp_add,← two_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right low (sq_nonneg _)).trans (central_sq s)
  have count : (n.choose k:ℝ)^(r+1) = exp (↑(r+1:ℕ)*H) := by
    have pos := Nat.choose_pos hn
    rw [exp_nat_mul,← eh,exp_log (by positivity)]
  have gain2 : 2*H ≤ (q:ℝ)*log t*r := by
    have q1 : 2*H ≤ (q:ℝ)*t := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have g : t ≤ (r:ℝ)*log t := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith only [mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (q:ℝ)),q1]
  rw [count]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg cp r) (pow_le_pow_left₀ cp cb r) q) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply lt_of_le_of_lt _ small_exp
  apply exp_le_exp.mpr
  unfold a
  push_cast
  linarith only [hp,gain2,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (r:ℝ))]

def designs (n k q : ℕ) : Prop :=
  ∃ M : MatrixRows (Fin n) q, ∃ last : (Fin q → ℕ) → Row n,
    ∀ x z : Point n, weight x = k → weight z = k → batch M x = batch M z →
      read x (last (batch M x)) = read z (last (batch M z)) → x = z

theorem explicitDesign {t H : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (ht : 100 ≤ t) (et : log k = t) (eh : log (n.choose k : ℝ) = H)
    (hl : 10 ≤ log t) (hs : 8*log t ≤ t) (hq : 2*H ≤ q*(t-6*log t)) :
    designs n k q := by
  let D := ⌊(k:ℝ)/t^3⌋₊
  let r := ⌊t/8⌋₊
  obtain ⟨big,rp,rd,rl,gap,bk⟩ := designParams (D := D) (r := r) hk ht et hs rfl rfl
  have small := shortSmall (D := D) (q := q) hk hn ht et eh big rfl
    (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  have low := (popLogs hk hn (by linarith)).1
  rw [eh] at low
  have hp : 1 ≤ H := by nlinarith [logTwo,Nat.cast_nonneg (α := ℝ) k]
  have many := manySmall hk ht et hl hp eh (by omega) rl hq bk
  let A := univ.filter (fun x : Point n => weight x = k)
  have card : A.card ≤ n.choose k := by
    let B := (univ : Finset (Fin n)).powersetCard k
    have sz : B.card = n.choose k := by simp [B]
    rw [← sz]
    apply Finset.card_le_card_of_injOn supp
    · exact fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
    · intro x _ z _ h
      apply hamming_self_eq_zero
      rw [dist,h]
      simp
  have bound : firstBound n q D r A.card < 1 := by
    have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg A.card) (by exact_mod_cast card : (A.card:ℝ) ≤ n.choose k) (r+1))
      (by unfold central; positivity : 0 ≤ (central (D/r/2)^r)^q)
    unfold firstBound
    linarith only [small,many,le]
  obtain ⟨M,last,h⟩ := twoBatch A (k := k) (fun x hx => (mem_filter.mp hx).2) rp rd bound gap
  exact ⟨M,last,fun x z hx hz => h x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

/-- The first batch has a prescribed size. The budget below includes the last row.
    All logarithms in this statement are natural. -/
theorem twoBatchAsymptotic :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k ≤ n →
    let t := log (k:ℝ)
    let H := log (n.choose k:ℝ)
    let q := ⌈2*H/(t-6*log t)⌉₊
    designs n k q ∧ (q+1:ℝ)*t ≤ (2+52*log t/t)*H := by
  have g : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => log (log k) / log k) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp g
  filter_upwards [eventually_ge_atTop 1, g.eventually (eventually_ge_atTop 100),
    (tendsto_log_atTop.comp g).eventually (eventually_ge_atTop 10),
    ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))] with k hk ht hl hs
  intro n hn t H q
  change 100 ≤ t at ht
  change 10 ≤ log t at hl
  change log t / t < 1/8 at hs
  have tp : 0 < t := by linarith
  have cut : 8*log t ≤ t := by linarith [(div_lt_iff₀ tp).mp hs]
  have den : 0 < t-6*log t := by linarith
  have low : (k:ℝ)*log 2 ≤ H := (popLogs (k := k) hk hn (by change 1 ≤ t; linarith)).1
  have hp : 0 < H := lt_of_lt_of_le (mul_pos (by positivity) (log_pos one_lt_two)) low
  have hq : 2*H ≤ (q:ℝ)*(t-6*log t) := (div_le_iff₀ den).mp (Nat.le_ceil _)
  refine ⟨explicitDesign hk hn ht rfl rfl hl cut hq,?_⟩
  have sqt : t^2 ≤ (k:ℝ) := by
    apply (log_le_log_iff (by positivity : 0 < t^2) (by positivity : (0:ℝ)<k)).mp
    rw [log_pow]
    change (↑(2:ℕ):ℝ) * log t ≤ t
    push_cast
    linarith
  have e1 : 2*t ≤ (4*log t/t)*H := by
    rw [div_mul_eq_mul_div,le_div_iff₀ tp]
    nlinarith [mul_le_mul_of_nonneg_left logTwo (by positivity : (0:ℝ) ≤ k)]
  have e2 : 2*H/(t-6*log t)*t ≤ (2+48*log t/t)*H := by
    rw [div_mul_eq_mul_div,div_le_iff₀ den]
    have a : 2*t ≤ (2+48*log t/t)*(t-6*log t) := by
      field_simp
      nlinarith [mul_nonneg (by linarith : 0 ≤ log t) (sub_nonneg.mpr cut)]
    linarith only [mul_le_mul_of_nonneg_right a hp.le]
  have ub : (q:ℝ) < 2*H/(t-6*log t)+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [mul_lt_mul_of_pos_right ub tp,e1,e2,
    show (52*log t/t) * H = (4*log t/t)*H + (48*log t/t)*H by ring]

#print axioms QGT.Atom.pureDominates
#print axioms QGT.Atom.purePower
#print axioms QGT.Atom.central_bound
#print axioms QGT.Atom.disjointBases
#print axioms Lemma5.disjointRealBases
#print axioms first_stage
#print axioms last_row
#print axioms twoBatch
#print axioms explicitDesign
#print axioms twoBatchAsymptotic

end
end QGT.Batch

/- Expected test cost with causal stopping. See actualExpectedCost.
   Shared steps from Feedback.lean are included for single-file checking. -/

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

end QGT

/- Layer counts and budget padding for the asymptotic converse.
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

/-- An eventual assertion along an arbitrary sequence of instances. -/
def Eventually (p : Nat → Prop) := ∃ i, ∀ j, i ≤ j → p j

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

end
end QGT.Design

open Finset
namespace QGT.Sym
noncomputable section
variable {n k : ℕ}

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def layer (n k : ℕ) := (univ : Row n).powersetCard k
def move (e : Perm n) (x : Row n) := x.map e.toEmbedding

theorem mem_layer {x : Row n} : x ∈ layer n k ↔ x.card = k := by simp [layer]
theorem move_mem (e : Perm n) {x : Row n} (hx : x ∈ layer n k) :
    move e x ∈ layer n k := by simpa [mem_layer,move] using hx
theorem undo (e : Perm n) (x : Row n) : move e.symm (move e x) = x := by
  ext i
  simp [move,mem_map_equiv]
theorem composed (g e : Perm n) (x : Row n) :
    move (g*e) x = move g (move e x) := by
  unfold move
  rw [map_map]
  rfl

theorem transit {x y : Row n} (h : x.card = y.card) : ∃ e : Perm n, move e x = y := by
  let a : (↥x) ≃ (↥y) := Fintype.equivOfCardEq (by simpa using h)
  let b : {i : Fin n // i ∉ x} ≃ {i : Fin n // i ∉ y} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl,h])
  let e := ((Equiv.sumCompl (fun i => i ∈ x)).symm.trans
    (Equiv.sumCongr a b)).trans (Equiv.sumCompl (fun i => i ∈ y))
  refine ⟨e,eq_of_subset_of_card_le ?_ (by simp [move,h])⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  change e i ∈ y
  simp only [e,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hi]
  exact (a ⟨i,hi⟩).property

def avg {X : Type} (s : Finset X) (f : X → ℝ) := (∑ i ∈ s, f i) / s.card
theorem avg_const {X : Type} {s : Finset X} (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  have h : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h.ne']
theorem perm_avg (f : Row n → ℝ) (x : Row n) (hx : x ∈ layer n k) :
    avg univ (fun e : Perm n => f (move e x)) = avg (layer n k) f := by
  let S := layer n k
  let g := fun y => avg univ (fun e : Perm n => f (move e y))
  have eq (y) (hy : y ∈ S) : g y = g x := by
    obtain ⟨e,rfl⟩ := transit ((mem_layer.mp hx).trans (mem_layer.mp hy).symm)
    unfold g avg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight e) _ _ fun a => congrArg f (composed a e x).symm
  have sum (e : Perm n) : ∑ y ∈ S, f (move e y) = ∑ y ∈ S, f y := by
    exact sum_bij' (fun y _ => move e y) (fun y _ => move e.symm y)
      (fun _ h => move_mem _ h) (fun _ h => move_mem _ h)
      (fun _ _ => undo _ _) (fun y _ => undo e.symm y) (fun _ _ => rfl)
  calc
    g x = avg S (fun _ => g x) := (avg_const ⟨x,hx⟩ _).symm
    _ = avg S g := by unfold avg; rw [sum_congr rfl (fun i hi => (eq i hi).symm)]
    _ = avg univ (fun e : Perm n => avg S (fun y => f (move e y))) := by
      unfold g avg
      rw [← sum_div,← sum_div,div_right_comm,sum_comm]
    _ = avg S f := by
      simp only [avg,sum]
      exact avg_const univ_nonempty _

structure Plan (n : ℕ) where
  ask : List ℕ → Row n
  out : List ℕ → Finset (Row n)

def run (A : Plan n) (x : Row n) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | q+1, h =>
    let a := (A.ask h ∩ x).card
    a :: run A x q (a::h)

def legal (k L : ℕ) (fixed : Bool) (A : Plan n) : Prop :=
  (∀ h, A.out h ⊆ layer n k ∧ (A.out h).card ≤ L) ∧
  (fixed = true → ∀ h h' : List ℕ, h.length = h'.length → A.ask h = A.ask h')

def hits (q d : ℕ) (A : Plan n) (x : Row n) : Prop :=
  ∃ y ∈ A.out (run A x q []), (x \ y).card ≤ d

open Classical in
def score (q d : ℕ) (A : Plan n) (x : Row n) : ℝ :=
  if hits q d A x then 1 else 0

def emb (e : Perm n) : Row n ↪ Row n :=
  ⟨move e,Function.LeftInverse.injective (g := move e.symm) (undo e)⟩
def rename (e : Perm n) (A : Plan n) : Plan n :=
  ⟨fun h => move e.symm (A.ask h),fun h => (A.out h).map (emb e.symm)⟩

theorem rename_legal {A : Plan n} {L : ℕ} {f : Bool} (ha : legal k L f A) (e : Perm n) :
    legal k L f (rename e A) := by
  refine ⟨fun h => ⟨?_,by simpa [rename] using (ha.1 h).2⟩,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact move_mem e.symm ((ha.1 h).1 hy)
  · intro hf h h' he
    exact congrArg (move e.symm) (ha.2 hf h h' he)

theorem rename_run (A : Plan n) (e : Perm n) (x : Row n) (q : ℕ) (h : List ℕ) :
    run (rename e A) x q h = run A (move e x) q h := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih =>
    have hh : ((rename e A).ask h ∩ x).card = (A.ask h ∩ move e x).card := by
      rw [← card_map (f := e.toEmbedding),map_inter]
      change (move e (move e.symm (A.ask h)) ∩ move e x).card = _
      rw [show move e (move e.symm (A.ask h)) = _ from undo e.symm (A.ask h)]
    simp only [run,hh,ih]

theorem rename_score (A : Plan n) (e : Perm n) (x : Row n) (q d : ℕ) :
    score q d (rename e A) x = score q d A (move e x) := by
  classical
  have he (y : Row n) : (x \ move e.symm y).card = (move e x \ y).card := by
    rw [← card_map (f := e.toEmbedding),map_sdiff]
    change (move e x \ move e (move e.symm y)).card = _
    rw [show move e (move e.symm y) = y from undo e.symm y]
  have hitiff : hits q d (rename e A) x ↔ hits q d A (move e x) := by
    unfold hits
    rw [rename_run]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact ⟨y,hy,le_trans (he y).ge h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨move e.symm y,mem_map.mpr ⟨y,hy,rfl⟩,(he y).symm ▸ h⟩
  simp only [score,hitiff]

/-- A real-weight lottery over deterministic response tables. -/
def randomized (n k q L d : ℕ) (f : Bool) (p : ℝ) :=
  ∃ (I : Type) (_inst : Fintype I) (w : I → ℝ) (A : I → Plan n),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, legal k L f (A i)) ∧
    ∀ x ∈ layer n k, p ≤ ∑ i, w i * score q d (A i) x

theorem det_iff (n k q L d : ℕ) (f : Bool) (p : ℝ) (hk : k ≤ n) :
    (∃ A : Plan n, legal k L f A ∧ p ≤ avg (layer n k) (score q d A)) ↔
    randomized n k q L d f p := by
  constructor
  · rintro ⟨A,ha,hp⟩
    let N := (Fintype.card (Perm n) : ℝ)
    have np : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
    refine ⟨Perm n,inferInstance,fun _ => N⁻¹,fun e => rename e A,
      fun _ => by positivity,?_,rename_legal ha,?_⟩
    · rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_inv_cancel₀ np.ne'
    intro x hx
    simp only [rename_score,← mul_sum]
    rw [mul_comm,← div_eq_mul_inv]
    have h := perm_avg (score q d A) x hx
    rw [avg,card_univ] at h
    exact hp.trans_eq h.symm
  · rintro ⟨I,inst,w,A,hw,sw,ha,h⟩
    let S := layer n k
    have he : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
    have cp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr he
    by_contra! hbad
    have lt (i : I) : ∑ x ∈ S, score q d (A i) x < p * S.card :=
      (div_lt_iff₀ cp).mp (hbad (A i) (ha i))
    have witness : ∃ i, 0 < w i := by
      by_contra! h0
      have e : (∑ i, w i) ≤ 0 := sum_nonpos fun i _ => h0 i
      linarith
    obtain ⟨i,hi⟩ := witness
    have le := sum_le_sum (s := S) (fun x hx => h x hx)
    rw [sum_const,nsmul_eq_mul,sum_comm] at le
    have bad : ∑ j, ∑ x ∈ S, w j * score q d (A j) x < ∑ j, w j * (p * S.card) := by
      apply sum_lt_sum
      · intro j _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (lt j).le (hw j)
      · refine ⟨i,mem_univ _,?_⟩
        rw [← mul_sum]
        exact mul_lt_mul_of_pos_left (lt i) hi
    rw [← sum_mul,sw,one_mul] at bad
    exact (not_lt.mpr (by rw [mul_comm]; exact le)) bad

/-- A finite optimum exists even though policies are defined on every history. -/
def won (k q d : ℕ) (A : Plan n) : Finset (Row n) := by
  classical
  exact (layer n k).filter (hits q d A)

theorem mean_eq (q d : ℕ) (A : Plan n) :
    avg (layer n k) (score q d A) = ((won k q d A).card : ℝ) / (layer n k).card := by
  classical
  simp only [avg,score,sum_boole,won]

def Best (n k q L d : ℕ) (f : Bool) (p : ℝ) : Prop :=
  randomized n k q L d f p ∧
    ∀ A : Plan n, legal k L f A → avg (layer n k) (score q d A) ≤ p

theorem bestExists (n k q L d : ℕ) (f : Bool) (hk : k ≤ n) :
    ∃ p, Best n k q L d f p := by
  classical
  let C := univ.filter fun i : Finset (Row n) => ∃ A : Plan n, legal k L f A ∧ won k q d A = i
  let empty : Plan n := ⟨fun _ => ∅,fun _ => ∅⟩
  have emp : legal k L f empty := by simp [legal,empty]
  have ne : C.Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_univ _,empty,emp,rfl⟩⟩
  obtain ⟨i,hi,mx⟩ := exists_max_image C card ne
  obtain ⟨A,ha,rfl⟩ := (mem_filter.mp hi).2
  refine ⟨avg (layer n k) (score q d A),(det_iff _ _ _ _ _ _ _ hk).mp ⟨A,ha,le_rfl⟩,?_⟩
  intro B hb
  rw [mean_eq,mean_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (mx (won k q d B)
    (mem_filter.mpr ⟨mem_univ _,B,hb,rfl⟩))) (Nat.cast_nonneg _)

end
end QGT.Sym

namespace QGT.Sym
open Finset Filter Topology Real QGT.Design QGT.Rate
noncomputable section
variable {n k q L : ℕ} {f : Bool}

def asStrategy (A : Plan n) (ha : legal k L f A) : Strategy L where
  ask h := mark (wordOf (A.ask h))
  out h := (A.out h).toList.map wordOf
  bound h := by simpa using (ha.1 h).2

theorem asRun (A : Plan n) (ha : legal k L f A) (x : Row n) (h : List ℕ) :
    transcript n (asStrategy A ha).ask (bits (mark (wordOf x))) q h = run A x q h := by
  induction q generalizing h with
  | zero => rfl
  | succ q ih =>
    rw [transcript, run]
    have u : dot n (bits (mark (wordOf x))) (bits ((asStrategy A ha).ask h)) =
        (A.ask h ∩ x).card := readWord x (A.ask h)
    rw [u,ih]

theorem hitExact (A : Plan n) (ha : legal k L f A) {x : Row n} (hx : x ∈ layer n k) :
    hits q 0 A x ↔ x ∈ A.out (run A x q []) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have sub : x ⊆ y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have ey := mem_layer.mp ((ha.1 _).1 hy)
    have heq := eq_of_subset_of_card_le sub (ey.trans (mem_layer.mp hx).symm).le
    subst y
    exact hy
  · intro h
    exact ⟨x,h,by simp⟩

theorem embedded (A : Plan n) (ha : legal k L f A) :
    (won k q 0 A).card ≤ best n k q L := by
  classical
  apply le_trans _ (leBest n k q (asStrategy A ha))
  unfold QGT.Rate.count
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card_of_injOn wordOf _ wordInj.injOn
  intro s hs
  obtain ⟨hx,hit⟩ := mem_filter.mp hs
  apply List.mem_toFinset.mpr
  apply hitMember
  · apply (fullLayer _ _ _).mpr
    exact ⟨by simp [wordOf],(wordWt s).trans (mem_layer.mp hx)⟩
  · rw [asRun]
    exact List.mem_map.mpr ⟨s,mem_toList.mpr ((hitExact _ ha hx).mp hit),rfl⟩

def matrixPlan (M : MatrixRows (Fin n) q) (dec : (Fin q → ℕ) → Finset (Row n)) :
    Plan n where
  ask h := if u : h.length < q then M ⟨h.length,u⟩ else ∅
  out h := dec (observation q h)

theorem matrixLegal (M : MatrixRows (Fin n) q) (dec : (Fin q → ℕ) → Finset (Row n))
    (hd : ∀ z, dec z ⊆ consistent M k z ∧ (dec z).card ≤ L) :
    legal k L f (matrixPlan M dec) := by
  refine ⟨fun h => ⟨?_,(hd _).2⟩,?_⟩
  · intro x hx
    exact (mem_filter.mp ((hd (observation q h)).1 hx)).1
  · intro _ a b e
    simp only [matrixPlan,e]

theorem matrixRun (M : MatrixRows (Fin n) q) (dec : (Fin q → ℕ) → Finset (Row n))
    (x : Row n) (m : ℕ) (h : List ℕ) (hm : h.length + m ≤ q) :
    run (matrixPlan M dec) x m h =
      transcript n (rowAsk M) (bits (mark (wordOf x))) m h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    have hq : h.length < q := by omega
    have eq : dot n (bits (mark (wordOf x))) (bits (rowAsk M h)) =
        ((matrixPlan M dec).ask h ∩ x).card := by
      simp only [rowAsk,matrixPlan,dite_eq_left hq]
      exact readWord x _
    rw [run,transcript,eq,ih _ (by simp; omega)]

theorem meanMatrix (M : MatrixRows (Fin n) q) (dec : (Fin q → ℕ) → Finset (Row n))
    (hd : ∀ z, dec z ⊆ consistent M k z ∧ (dec z).card ≤ L) :
    avg (layer n k) (score q 0 (matrixPlan M dec)) =
      ((recovered M k dec).card : ℝ) / (n.choose k : ℝ) := by
  classical
  rw [mean_eq]
  have he : won k q 0 (matrixPlan M dec) = recovered M k dec := by
    apply filter_congr
    intro x hx
    rw [hitExact _ (matrixLegal (f := true) M dec hd) hx,matrixRun _ _ _ _ _ (by simp)]
    simp only [matrixPlan,observation_eq]
  rw [he]
  simp [QGT.Sym.layer]

theorem optSandwich (F : Family) (i : ℕ) {p : ℝ}
    (h : Best (F.n i) (F.k i) (F.q i) (F.L i) 0 f p) :
    lower F i ≤ p ∧ p ≤ prob F i := by
  have hk : F.k i ≤ F.n i := by have := F.half i; omega
  obtain ⟨M,dec,hd,lo⟩ := finiteAchievability _ _ (F.q i) _ hk (F.nonempty i)
  have lb := h.2 _ (matrixLegal M dec hd)
  rw [meanMatrix M dec hd] at lb
  refine ⟨lo.trans lb,?_⟩
  obtain ⟨A,ha,up⟩ := (det_iff _ _ _ _ _ _ _ hk).mpr h.1
  apply up.trans
  rw [mean_eq,prob,N_choose]
  have sz : (layer (F.n i) (F.k i)).card = (F.n i).choose (F.k i) := by simp [QGT.Sym.layer]
  rw [sz]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (embedded A ha)) (Nat.cast_nonneg _)

theorem worstExponent (F : Family) (fixed : Bool) {c v : ℝ}
    (hc : Tendsto (budgetRate F) atTop (𝓝 c))
    (hv : Tendsto (listRate F) atTop (𝓝 v)) :
    ∃ P : ℕ → ℝ, (∀ i, Best (F.n i) (F.k i) (F.q i) (F.L i) 0 fixed (P i)) ∧
    Tendsto (fun i => log (P i) / H F i) atTop (𝓝 (-max (1-c/2-v) 0)) ∧
    (1 < c/2+v → Tendsto P atTop (𝓝 1)) := by
  choose P hp using fun i => bestExists (F.n i) (F.k i) (F.q i) (F.L i) 0 fixed
    (by have := F.half i; omega)
  have h (i) := optSandwich F i (hp i)
  refine ⟨P,hp,sandwich_limit F hc hv P (fun i => (h i).1) (fun i => (h i).2),?_⟩
  intro hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (lower_reliable F hc hv hs)
    tendsto_const_nhds (fun i => (h i).1)
  intro i
  apply (h i).2.trans
  have hn : 0 < N F i := lt_of_lt_of_le (by decide : 0 < 2) (Nlarge F i)
  rw [prob,div_le_iff₀ (by positivity : (0:ℝ) < N F i),one_mul]
  exact_mod_cast (show optimum F i ≤ N F i from bestLE _ _ _ _)

#print axioms worstExponent

end
end QGT.Sym

namespace QGT.Sym
open Finset Filter Topology Real QGT.Design QGT.Rate
noncomputable section
variable {n k q : ℕ}

/- A deterministic stopping rule, represented by its cost, success indicator
and a common query tree. At each cutoff the truncated decoder must recognize
every success already obtained. -/
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
theorem splitMass {I : Type} [Fintype I] (g : Ω → I)
    (hm : ∀ i, MeasurableSet {ω | g ω = i}) (P : I → Prop) [DecidablePred P] :
    μ.real {ω | P (g ω)} = ∑ i, if P i then μ.real {ω | g ω = i} else 0 := by
  classical
  let S := univ.filter P
  let E := fun i => {ω | g ω = i}
  have eq : {ω | P (g ω)} = ⋃ i ∈ S, E i := by
    ext ω
    simp [S,E]
  have dis : (S : Set I).PairwiseDisjoint E := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne (Eq.trans (Eq.symm hi) hj)
  rw [eq,← sum_filter]
  exact measureReal_biUnion_finset dis (fun i _ => hm i)

/-- Randomness is independent of the input. Only the success events on the
    actual layer need to be measurable. The seed space need not be finite. -/
theorem derandomize {L q d : ℕ} {f : Bool} (A : Ω → Plan n)
    (ha : ∀ ω, legal k L f (A ω))
    (hm : ∀ x ∈ layer n k, MeasurableSet {ω | hits q d (A ω) x}) :
    ∃ B : Plan n, legal k L f B ∧
      avg (layer n k) (fun x => μ.real {ω | hits q d (A ω) x}) ≤
      avg (layer n k) (score q d B) := by
  classical
  let S := layer n k
  let g := fun ω => S.filter (hits q d (A ω))
  have measurable (i : Finset (Row n)) : MeasurableSet {ω | g ω = i} := by
    have eq : {ω | g ω = i} = ⋂ x : Row n, {ω | x ∈ g ω ↔ x ∈ i} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact Finset.ext_iff
    rw [eq]
    apply MeasurableSet.iInter
    intro x
    have hx : MeasurableSet {ω | x ∈ g ω} := by
      by_cases h : x ∈ S
      · simpa only [g,mem_filter,h,true_and] using hm x h
      · simp [g,h]
    by_cases h : x ∈ i
    · simpa only [h,iff_true] using hx
    · simp only [h,iff_false]
      exact hx.compl
  let w := fun i => μ.real {ω | g ω = i}
  have norm : ∑ i, w i = 1 := by
    simpa [w] using (splitMass μ g measurable (fun _ => True)).symm
  let P := univ.filter fun i => ∃ ω, g ω = i
  have pe : P.Nonempty := by
    by_contra h
    have hz (i) : w i = 0 := by
      have e : {ω | g ω = i} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => h ⟨i,mem_filter.mpr ⟨mem_univ _,ω,hω⟩⟩)
      simp [w,e]
    simp [hz] at norm
  obtain ⟨i,hi,hmax⟩ := exists_max_image P card pe
  obtain ⟨ω,rfl⟩ := (mem_filter.mp hi).2
  refine ⟨A ω,ha ω,div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
  have ht (x) (hx : x ∈ S) : μ.real {v | hits q d (A v) x} =
      ∑ j, w j * (if x ∈ j then (1:ℝ) else 0) := by
    have h := splitMass μ g measurable (fun j => x ∈ j)
    simpa [g,hx,w,mul_ite] using h
  have cnt (j : Finset (Row n)) : (∑ x ∈ S, if x ∈ j then (1:ℝ) else 0) ≤ j.card := by
    rw [sum_boole]
    exact_mod_cast card_le_card (show S.filter (· ∈ j) ⊆ j from fun _ h => (mem_filter.mp h).2)
  have upper (j : Finset (Row n)) :
      (∑ x ∈ S, w j * (if x ∈ j then (1:ℝ) else 0)) ≤ w j * (g ω).card := by
    rw [← mul_sum]
    by_cases h : ∃ v, g v = j
    · exact mul_le_mul_of_nonneg_left ((cnt j).trans (by exact_mod_cast hmax j (mem_filter.mpr ⟨mem_univ _,h⟩))) measureReal_nonneg
    · have e : {v | g v = j} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun v hv => h ⟨v,hv⟩
      simp [w,e]
  rw [sum_congr rfl ht,sum_comm]
  apply le_trans (sum_le_sum fun j _ => upper j)
  rw [← sum_mul,norm,one_mul]
  simp only [score,sum_boole,g,S,le_refl]

structure Stopping (n k : ℕ) where
  t : Row n → ℕ
  ok : Row n → Bool
  tree : List ℕ → Row n
  dec : ℕ → List ℕ → Finset (Row n)
  valid : ∀ m, legal k 1 false ⟨tree,dec m⟩
  early : ∀ m x, x ∈ layer n k → ok x = true → t x ≤ m →
    hits m 0 ⟨tree,dec m⟩ x
  causal : ∀ x ∈ layer n k, ∀ y ∈ layer n k,
    run (⟨tree,dec (t x)⟩ : Plan n) x (t x) [] = run ⟨tree,dec (t x)⟩ y (t x) [] → t x = t y

def reward (S : Stopping n k) (x : Row n) : ℝ := if S.ok x then 1 else 0
def time (S : Stopping n k) (x : Row n) : ℝ := S.t x

def hard (n k m : ℕ) := (best n k m 1:ℝ)/(n.choose k:ℝ)

theorem truncated (S : Stopping n k) (m : ℕ) :
    (m:ℝ)*(avg (layer n k) (reward S) - hard n k m) ≤ avg (layer n k) (time S) := by
  classical
  let A : Plan n := ⟨S.tree,S.dec m⟩
  have b : avg (layer n k) (score m 0 A) ≤ hard n k m := by
    rw [mean_eq,show (layer n k).card = n.choose k by simp [QGT.Sym.layer]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (embedded _ (S.valid m))) (Nat.cast_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl b) (Nat.cast_nonneg m))
  unfold avg
  rw [← sub_div,← mul_div_assoc,← sum_sub_distrib,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  have e : S.ok x = true → S.t x ≤ m → hits m 0 A x := S.early m x hx
  unfold reward score time
  by_cases h : S.ok x = true
  · by_cases h1 : S.t x ≤ m
    · simp [h,e h h1]
    · have lt : (m:ℝ) ≤ S.t x := by exact_mod_cast (lt_of_not_ge h1).le
      rw [ite_eq_left h]; split <;> simp; exact_mod_cast lt
  · rw [ite_eq_right h]; split <;> simp; linarith [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) (S.t x)]

/-- Finite real-weight randomization. Both performance criteria are included. -/
def FiniteFeasible (n k : ℕ) (worst : Bool) (ρ C : ℝ) :=
  ∃ (I : Type) (_inst : Fintype I) (w : I → ℝ) (S : I → Stopping n k),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ρ ≤ ∑ i, w i * avg (layer n k) (reward (S i)) ∧
    (∑ i, w i * avg (layer n k) (time (S i))) ≤ C ∧
    (worst = true → ∀ x ∈ layer n k,
      ρ ≤ ∑ i, w i * reward (S i) x ∧ (∑ i, w i * time (S i) x) ≤ C)

theorem finiteLower {worst : Bool} {ρ C : ℝ} (h : FiniteFeasible n k worst ρ C) (m : ℕ) :
    (m:ℝ)*(ρ-hard n k m) ≤ C := by
  obtain ⟨I,inst,w,S,hw,sw,hp,hc,_⟩ := h
  apply le_trans _ hc
  have a := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (truncated (S i) m) (hw i)
  simp_rw [← mul_assoc,mul_comm (w _) (m:ℝ),mul_assoc (m:ℝ),mul_sub (w _)] at a
  rw [← mul_sum,sum_sub_distrib,← sum_mul,sw,one_mul] at a
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hp le_rfl) (Nat.cast_nonneg m)).trans a

open MeasureTheory
/-- The time bound controls every partial sum in the tail formula for
    expectation. A common seed law is used for all inputs. -/
def Measured (n k : ℕ) (worst : Bool) (ρ C : ℝ) :=
  ∃ (Ω : Type) (_M : MeasurableSpace Ω) (μ : Measure Ω) (_P : IsProbabilityMeasure μ)
    (S : Ω → Stopping n k) (T : Row n → ℝ),
    (∀ x ∈ layer n k, MeasurableSet {ω | (S ω).ok x = true}) ∧
    (∀ m x, x ∈ layer n k → MeasurableSet {ω | m < (S ω).t x}) ∧
    (∀ m x, x ∈ layer n k → MeasurableSet {ω |
      hits m 0 ⟨(S ω).tree,(S ω).dec m⟩ x}) ∧
    (∀ x ∈ layer n k, ∀ m : ℕ, ∑ j ∈ range m, μ.real {ω | j < (S ω).t x} ≤ T x) ∧
    ρ ≤ avg (layer n k) (fun x => μ.real {ω | (S ω).ok x = true}) ∧
    avg (layer n k) T ≤ C ∧ (worst = true → ∀ x ∈ layer n k,
      ρ ≤ μ.real {ω | (S ω).ok x = true} ∧ T x ≤ C)

theorem measuredLower {worst : Bool} {ρ C : ℝ} (h : Measured n k worst ρ C) (m : ℕ) :
    (m:ℝ)*(ρ-hard n k m) ≤ C := by
  classical
  obtain ⟨Ω,mΩ,μ,pr,S,T,_,_,hm,hT,hp,hc,_⟩ := h
  let A := fun ω => (⟨(S ω).tree,(S ω).dec m⟩ : Plan n)
  obtain ⟨B,hb,he⟩ := derandomize μ A (fun ω => (S ω).valid m) (hm m)
  have b : avg (layer n k) (score m 0 B) ≤ hard n k m := by
    rw [mean_eq,show (layer n k).card = n.choose k by simp [QGT.Sym.layer]]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (embedded _ hb)) (Nat.cast_nonneg _)
  apply le_trans _ hc
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hp (he.trans b)) (Nat.cast_nonneg m))
  unfold avg
  rw [← sub_div,← mul_div_assoc,← sum_sub_distrib,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x hx
  let E := {ω | (S ω).ok x = true}
  let D := {ω | hits m 0 (A ω) x}
  let R := fun j : ℕ => {ω | j < (S ω).t x}
  have sub : E ⊆ D ∪ R m := by
    intro ω hw
    rcases le_or_gt ((S ω).t x) m with h1|h1
    · exact Or.inl ((S ω).early m x hx hw h1)
    · exact Or.inr h1
  have u : μ.real E ≤ μ.real D + μ.real (R m) :=
    (measureReal_mono sub).trans (measureReal_union_le _ _)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr u) (Nat.cast_nonneg m))
  apply le_trans _ (hT x hx m)
  rw [show (m:ℝ)*μ.real (R m) = ∑ _i ∈ range m, μ.real (R m) by
    rw [sum_const,card_range,nsmul_eq_mul]]
  apply sum_le_sum
  intro j hj
  have s : R m ⊆ R j := fun ω hω => lt_trans (mem_range.mp hj) (show m < (S ω).t x from hω)
  exact measureReal_mono s

def Feasible (n k : ℕ) (worst : Bool) (ρ C : ℝ) :=
  FiniteFeasible n k worst ρ C ∨ Measured n k worst ρ C
theorem stopLower {worst : Bool} {ρ C : ℝ} (h : Feasible n k worst ρ C) (m : ℕ) :
    (m:ℝ)*(ρ-hard n k m) ≤ C := h.elim (fun h => finiteLower h m) (fun h => measuredLower h m)

#print axioms measuredLower

def budget (F : Family) (b : ℝ) : Family where
  n := F.n
  k := F.k
  L _ := 1
  q i := ⌊b*scale F i⌋₊
  nonempty _ := by decide
  grows := F.grows
  half := F.half
  positive := F.positive

theorem budgetConv (F : Family) {b : ℝ} (hb : 0 < b) :
    Tendsto (budgetRate (budget F b)) atTop (𝓝 b) := by
  have z : Tendsto (fun i => 1/scale F i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (scale_grows F)
  have l := z.const_sub b
  rw [sub_zero] at l
  have both : ∀ᶠ i in atTop, b-1/scale F i ≤ budgetRate (budget F b) i ∧
      budgetRate (budget F b) i ≤ b := by
    filter_upwards [(scale_grows F).eventually (eventually_gt_atTop 0)] with i hi
    have id : budgetRate (budget F b) i = (⌊b*scale F i⌋₊:ℝ)/scale F i := by
      change (⌊b*scale F i⌋₊:ℝ)*ell F i/H F i = _
      unfold scale
      rw [div_div_eq_mul_div]
    rw [id,le_div_iff₀ hi,div_le_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    exact ⟨by linarith [Nat.lt_floor_add_one (b*scale F i)],Nat.floor_le (by positivity)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

theorem vanishes (F : Family) {b : ℝ} (hb : 0 < b) (lt : b < 2) :
    Tendsto (prob (budget F b)) atTop (𝓝 0) := by
  let G := budget F b
  have h : Tendsto (rate G) atTop (𝓝 (-max (1-b/2-0) 0)) := by
    obtain ⟨P,hp,lo⟩ := fixed_exists G
    have l : Tendsto (listRate G) atTop (𝓝 0) := by unfold listRate; simp [G,budget]
    exact sandwich_limit G (budgetConv F hb) l _ (fun i => (lo i).trans (fixed_upper G hp i))
      (fun _ => le_rfl)
  have hneg : -max (1-b/2-0) 0 < 0 := by linarith [le_max_left (1-b/2-0) (0:ℝ)]
  have g : Tendsto (fun i => log (prob G i)) atTop atBot := by
    apply tendsto_atBot.2
    intro c
    let r := max (1-b/2-0) 0 / 2
    have rp : 0 < r := by unfold r; linarith
    filter_upwards [h.eventually (gt_mem_nhds (show -max (1-b/2-0) 0 < -r by unfold r;linarith)),
      (H_grows G).eventually (eventually_ge_atTop (-c/r))] with i hi hi'
    have a := (div_le_iff₀ (Hpos G i)).mp (show log (prob G i)/H G i ≤ -r from hi.le)
    linarith [(div_le_iff₀ rp).mp hi']
  refine (tendsto_exp_atBot.comp g).congr fun i => ?_
  have p := optimumPositive G i
  have np : 0 < N G i := by have := Nlarge G i; omega
  exact exp_log (by unfold prob; positivity : 0 < prob G i)

#print axioms vanishes
#print axioms finiteLower

def Final (n k q : ℕ) : Prop :=
  ∃ M : Fin q → Finset (Fin n), ∃ last : (Fin q → ℕ) → Finset (Fin n),
    ∀ x z : Finset (Fin n), x.card = k → z.card = k →
      (fun i => (M i ∩ x).card) = (fun i => (M i ∩ z).card) →
      ∀ y : Fin q → ℕ, y = (fun i => (M i ∩ x).card) →
        (last y ∩ x).card = (last y ∩ z).card → x = z

theorem run_add (A : Plan n) (x : Row n) (a b : ℕ) (h : List ℕ) :
    run A x (a+b) h = run A x a h ++ run A x b ((run A x a h).reverse ++ h) := by
  induction a generalizing h with
  | zero => simp [run]
  | succ a ih => simp only [Nat.succ_add,run,ih,List.reverse_cons,List.append_assoc,
      List.nil_append,List.cons_append]

theorem run_size (A : Plan n) (x : Row n) (a : ℕ) (h : List ℕ) :
    (run A x a h).length = a := by
  induction a generalizing h with
  | zero => rfl
  | succ a ih => simp [run,ih]

theorem treeExists (h : Final n k q) :
    ∃ A : Plan n, ∀ x ∈ layer n k, ∀ z ∈ layer n k, run A x (q+1) [] = run A z (q+1) [] → x = z := by
  obtain ⟨M,last,e⟩ := h
  let base := matrixPlan M (fun _ => ∅)
  let A : Plan n := ⟨fun h => if h.length < q then base.ask h else
    last (observation q h.reverse),fun _ => ∅⟩
  have agree (x : Row n) (m : ℕ) (ys : List ℕ) (hm : ys.length+m ≤ q) :
      run A x m ys = run base x m ys := by
    induction m generalizing ys with
    | zero => rfl
    | succ m ih =>
      have ha : A.ask ys = base.ask ys := ite_eq_left (by omega : ys.length < q)
      rw [run,run,ha,ih _ (by simp;omega)]
  have obs (x) : observation q (run A x q []) = answers M x := by
    rw [agree _ _ _ (by simp)]
    unfold base
    rw [matrixRun _ _ _ _ _ (by simp),observation_eq]
  have rr (x) : run A x (q+1) [] = run A x q [] ++ [(last (answers M x) ∩ x).card] := by
    rw [run_add]
    have ha : A.ask ((run A x q []).reverse ++ []) = last (answers M x) := by
      simp only [A,List.append_nil,List.length_reverse,List.reverse_reverse]
      change (if (run A x q []).length < q then _ else last (observation q (run A x q []))) = _
      rw [run_size,ite_eq_right (lt_irrefl _),obs]
    rw [run,ha,run]
  refine ⟨A,?_⟩
  intro x hx z hz he
  rw [rr,rr] at he
  have h1 := congrArg List.reverse he
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq,
    List.reverse_inj] at h1
  have same : answers M x = answers M z := by rw [← obs,← obs,h1.2]
  have b := h1.1
  rw [← same] at b
  exact e x z (mem_layer.mp hx) (mem_layer.mp hz) same _ rfl b

theorem fullStop (h : Final n k q) :
    ∃ S : Stopping n k, (∀ x, S.t x = q+1) ∧ ∀ x, S.ok x = true := by
  classical
  obtain ⟨A,ha⟩ := treeExists h
  let D := fun (m : ℕ) (ys : List ℕ) =>
    (layer n k).filter (fun x => run A x (q+1) [] = ys.take (q+1))
  have runEq (m) (x : Row n) : run (⟨A.ask,D m⟩ : Plan n) x m [] = run A x m [] := by
    suffices ∀ t ys, run (⟨A.ask,D m⟩ : Plan n) x t ys = run A x t ys from this m []
    intro t
    induction t with
    | zero => intro; rfl
    | succ t ih => intro ys; rw [run,run,ih]
  refine ⟨⟨fun _ => q+1,fun _ => true,A.ask,D,?_,?_,by intros; rfl⟩,fun _ => rfl,fun _ => rfl⟩
  · intro m
    refine ⟨fun ys => ⟨filter_subset _ _,card_le_one.mpr ?_⟩,by simp⟩
    intro x hx z hz
    obtain ⟨sx,ex⟩ := mem_filter.mp hx
    obtain ⟨sz,ez⟩ := mem_filter.mp hz
    exact ha x sx z sz (ex.trans ez.symm)
  · intro m x hx _ hm
    refine ⟨x,?_,by simp⟩
    rw [runEq]
    refine mem_filter.mpr ⟨hx,?_⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [run_add A x (q+1) u,List.take_append_of_le_length (by rw [run_size]),List.take_of_length_le (by rw [run_size])]

theorem runOrSkip (h : Final n k q) (hk : k ≤ n) (worst : Bool) {ρ : ℝ} (hp : 0 ≤ ρ) (hu : ρ ≤ 1) :
    FiniteFeasible n k worst ρ (ρ*((q:ℝ)+1)) := by
  obtain ⟨S,t,ok⟩ := fullStop h
  let E : Stopping n k := ⟨fun _ => 0,fun _ => false,fun _ => ∅,fun _ _ => ∅,
    by simp [legal],by simp,by intros; rfl⟩
  have ne : (layer n k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  refine ⟨Bool,inferInstance,fun b => if b then ρ else 1-ρ,fun b => if b then S else E,
    by intro b;cases b <;> simp [hp,hu],?_,?_,?_,?_⟩
  · simp
  · have h1 : reward S = (fun _ => 1) := by funext x; simp [reward,ok]
    have h0 : reward E = (fun _ => 0) := by funext x; rfl
    simp [h1,h0,avg_const ne]
  · have h1 : time S = (fun _ => (q:ℝ)+1) := by funext x; simp [time,t]
    have h0 : time E = (fun _ => 0) := by funext x; simp [time,E]
    simp [h1,h0,avg_const ne]
  · simp [reward,time,t,ok,E]

#print axioms runOrSkip

def CostSet (F : Family) (worst : Bool) (ρ : ℝ) (i : ℕ) :=
  {v : ℝ | ∃ C, Feasible (F.n i) (F.k i) worst ρ C ∧ v = C / scale F i}

/-- Instantiated by fullDesign below. -/
def BatchBound : Prop :=
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k ≤ n →
    let t := log (k:ℝ)
    let H := log (n.choose k:ℝ)
    ∃ q, Final n k q ∧ (q+1:ℝ)*t ≤ (2+52*log t/t)*H

theorem costLimit (design : BatchBound) (F : Family) (worst : Bool)
    {ρ : ℝ} (hp : 0 < ρ) (hu : ρ ≤ 1) :
    Tendsto (fun i => sInf (CostSet F worst ρ i)) atTop (𝓝 (2*ρ)) := by
  let C := CostSet F worst ρ
  have kg : Tendsto F.k atTop atTop := tendsto_atTop.2 fun K => eventually_atTop.2 (F.grows K)
  have upper : ∀ᶠ i in atTop, ∃ y ∈ C i, y ≤ (2 + 52*(log (ell F i)/ell F i))*ρ := by
    filter_upwards [kg.eventually design,(ell_grows F).eventually (eventually_gt_atTop 0)] with i h ht
    obtain ⟨q,hq,le⟩ := h (F.n i) (F.half i)
    have e := runOrSkip hq (by have := F.half i;omega) worst hp.le hu
    refine ⟨_,⟨_,Or.inl e,rfl⟩,?_⟩
    have ll : (q+1:ℝ)*ell F i ≤ (2+52*log (ell F i)/ell F i)*H F i := by
      rw [H,N_choose];exact le
    rw [scale,div_div_eq_mul_div,div_le_iff₀ (Hpos F i),← mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_right ll hp.le]
  have low (b : ℝ) (hb : 0 < b) :
      ∀ᶠ i in atTop, ∀ y ∈ C i, budgetRate (budget F b) i * (ρ-prob (budget F b) i) ≤ y := by
    filter_upwards [(scale_grows F).eventually (eventually_gt_atTop 0)] with i hi
    rintro y ⟨v,hv,rfl⟩
    have a := stopLower hv ((budget F b).q i)
    have e : prob (budget F b) i = hard (F.n i) (F.k i) ((budget F b).q i) := by
      rw [prob,N_choose];rfl
    have t : budgetRate (budget F b) i = ((budget F b).q i:ℝ)/scale F i := by
      rw [scale, div_div_eq_mul_div];rfl
    rw [e,t,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right a hi.le
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨b,hb,lt⟩ := exists_between (max_lt (by norm_num : (0:ℝ)<2) ((div_lt_iff₀ hp).mpr hx))
    have bp := (max_lt_iff.mp hb).1
    have bc := (budgetConv F bp).mul ((vanishes F bp lt).const_sub ρ)
    rw [sub_zero] at bc
    have h := (div_lt_iff₀ hp).mp (max_lt_iff.mp hb).2
    filter_upwards [bc.eventually (lt_mem_nhds h),upper,low b bp] with i hi hU hl
    obtain ⟨v,hv,_⟩ := hU
    exact lt_of_lt_of_le hi (le_csInf ⟨v,hv⟩ hl)
  · intro x hx
    have r : Tendsto (fun i => log (ell F i)/ell F i) atTop (𝓝 0) := by
      simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
        (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (ell_grows F)
    have c := ((r.const_mul 52).const_add 2).mul_const ρ
    rw [mul_zero,add_zero] at c
    filter_upwards [c.eventually (gt_mem_nhds hx),upper,low 1 zero_lt_one] with i hi hU hl
    obtain ⟨v,hv,hv'⟩ := hU
    exact lt_of_le_of_lt (csInf_le (show BddBelow (C i) from ⟨_,hl⟩) hv) (lt_of_le_of_lt hv' hi)

#print axioms costLimit

end
end QGT.Sym
namespace QGT.Sym
open Finset Filter Topology Real QGT.Batch Lemma5 QGT.Design QGT.Rate
noncomputable section
theorem fullDesign :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k ≤ n →
    let t := log (k:ℝ)
    let H := log (n.choose k:ℝ)
    ∃ q, Final n k q ∧ (q+1:ℝ)*t ≤ (2+52*log t/t)*H := by
  filter_upwards [twoBatchAsymptotic] with k hk
  intro n hn t H
  obtain ⟨⟨M,last,h⟩,e⟩ := hk n hn
  refine ⟨_,⟨M,last,?_⟩,e⟩
  let code := fun x : Finset (Fin n) => fun i : Fin n => if i ∈ x then (1:F2) else 0
  have inv (x : Finset (Fin n)) : supp (code x) = x := by
    ext i
    simp [supp,code]
  intro x z hx hz he y hy hl
  have w (x : Finset (Fin n)) : weight (code x) = x.card := congrArg Finset.card (inv x)
  have a : batch M (code x) = y := by rw [batch,inv,hy]; rfl
  have b : batch M (code z) = y := by rw [batch,inv,hy,he]; rfl
  have same := h (code x) (code z) ((w _).trans hx) ((w _).trans hz) (a.trans b.symm)
    (by rw [a,b,QGT.Batch.read,QGT.Batch.read,inv,inv]; exact hl)
  exact (inv x).symm.trans ((congrArg supp same).trans (inv z))

theorem expectedCost (F : Family) (worst : Bool)
    {ρ : ℝ} (hp : 0 < ρ) (hu : ρ ≤ 1) :
    Tendsto (fun i => sInf (CostSet F worst ρ i)) atTop (𝓝 (2*ρ)) :=
  costLimit fullDesign F worst hp hu

#print axioms expectedCost

end
end QGT.Sym

namespace QGT.Sym
open Finset MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
variable {n k : ℕ}
theorem tailIntegral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → ℕ)
    (hm : ∀ j, MeasurableSet {ω | j < t ω}) :
    (∫⁻ ω, (t ω : ℝ≥0∞) ∂μ) = ∑' j : ℕ, μ {ω | j < t ω} := by
  let g := fun j : ℕ => ({ω | j < t ω} : Set Ω).indicator (1 : Ω → ℝ≥0∞)
  have h (ω : Ω) : (t ω : ℝ≥0∞) = ∑' j, g j ω := by
    rw [tsum_eq_sum (s := range (t ω)) (by
      intro j hj
      exact Set.indicator_of_notMem (show ω ∉ {ω | j < t ω} from fun h => hj (mem_range.mpr h)) _)]
    calc
      _ = ∑ _j ∈ range (t ω), (1:ℝ≥0∞) := by simp
      _ = _ := sum_congr rfl fun j hj => (Set.indicator_of_mem
        (show ω ∈ {ω | j < t ω} from mem_range.mp hj) (1 : Ω → ℝ≥0∞)).symm
  simp_rw [h]
  rw [lintegral_tsum (f := g) (fun j => (measurable_const.indicator (hm j)).aemeasurable)]
  exact tsum_congr fun j => lintegral_indicator_one (hm j)

theorem costIff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Ω → ℕ) (hm : ∀ j, MeasurableSet {ω | j < t ω}) (c : ℝ) :
    (∀ m : ℕ, ∑ j ∈ range m, μ.real {ω | j < t ω} ≤ c) ↔
    0 ≤ c ∧ (∫⁻ ω, (t ω : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal c := by
  rw [tailIntegral μ t hm,ENNReal.tsum_eq_iSup_nat,iSup_le_iff]
  have eq (m : ℕ) : ENNReal.ofReal (∑ j ∈ range m, μ.real {ω | j < t ω}) =
      ∑ j ∈ range m, μ {ω | j < t ω} := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    exact sum_congr rfl fun _ _ => ofReal_measureReal (measure_ne_top _ _)
  constructor
  · intro h
    exact ⟨by simpa using h 0,fun m => (eq m).symm.le.trans (ENNReal.ofReal_le_ofReal (h m))⟩
  · rintro ⟨hc,h⟩ m
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp ((eq m).le.trans (h m))

abbrev trace (A : List ℕ → Row n) (x : Row n) (m : ℕ) :=
  run (⟨A,fun _ => ∅⟩ : Plan n) x m []
theorem noOut (A : List ℕ → Row n) (d : List ℕ → Finset (Row n)) (x : Row n)
    (m : ℕ) (h : List ℕ) :
    run ⟨A,d⟩ x m h = run ⟨A,fun _ => ∅⟩ x m h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => simp only [run,ih]
theorem prefixTrace (A : List ℕ → Row n) (x : Row n) {l m : ℕ} (hl : l ≤ m) :
    (trace A x m).take l = trace A x l := by
  suffices ∀ h, (run (⟨A,fun _ => ∅⟩ : Plan n) x m h).take l =
      run ⟨A,fun _ => ∅⟩ x l h from this []
  induction l generalizing m with
  | zero => simp [run]
  | succ l ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro h
      simp only [run,List.take_succ_cons,ih (Nat.le_of_succ_le_succ hl)]

structure Algorithm (n k : ℕ) where
  ask : List ℕ → Row n
  stop : Row n → ℕ
  out : List ℕ → Finset (Row n)
  law : ∀ h, out h ⊆ layer n k ∧ (out h).card ≤ 1
  causal : ∀ x ∈ layer n k, ∀ y ∈ layer n k,
    trace ask x (stop x) = trace ask y (stop x) → stop x = stop y
def win (A : Algorithm n k) (x : Row n) :=
  x ∈ A.out (trace A.ask x (A.stop x))
open Classical in
def earlyList (A : Algorithm n k) (m : ℕ) (h : List ℕ) :=
  (layer n k).filter fun x => win A x ∧ A.stop x ≤ m ∧ trace A.ask x m = h
open Classical in
theorem singleton (A : Algorithm n k) (m : ℕ) (h : List ℕ) :
    earlyList A m h ⊆ layer n k ∧ (earlyList A m h).card ≤ 1 := by
  refine ⟨filter_subset _ _,card_le_one.mpr ?_⟩
  intro x hx y hy
  obtain ⟨ax,bx,cx,dx⟩ := mem_filter.mp hx
  obtain ⟨ay,byy,_,dy⟩ := mem_filter.mp hy
  have e := congrArg (List.take (A.stop x)) (dx.trans dy.symm)
  rw [prefixTrace _ _ cx,prefixTrace _ _ cx] at e
  have t := A.causal x ax y ay e
  unfold win at bx byy
  rw [← t,← e] at byy
  exact card_le_one.mp (A.law _).2 x bx y byy
theorem membership {x : Row n} (hx : x ∈ layer n k) (A : Plan n) (m : ℕ)
    (ha : legal k 1 false A) : hits m 0 A x ↔ x ∈ A.out (run A x m []) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have sub : x ⊆ y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero he))
    have eq := eq_of_subset_of_card_le sub ((mem_layer.mp ((ha.1 _).1 hy)).trans
      (mem_layer.mp hx).symm).le
    exact eq.symm ▸ hy
  · exact fun h => ⟨x,h,by simp⟩
theorem earlyExact (A : Algorithm n k) (m : ℕ) (x : Row n) (hx : x ∈ layer n k) :
    hits m 0 ⟨A.ask,earlyList A m⟩ x ↔ win A x ∧ A.stop x ≤ m := by
  rw [membership hx _ m ⟨singleton A m,by simp⟩,noOut]
  simp [earlyList,trace,hx]
open Classical in
def certify (A : Algorithm n k) : Stopping n k where
  t := A.stop
  ok x := decide (win A x)
  tree := A.ask
  dec := earlyList A
  valid m := ⟨singleton A m,by simp⟩
  early m x hx h e := (earlyExact A m x hx).mpr ⟨of_decide_eq_true h,e⟩
  causal x hx y hy h := by
    rw [noOut _ _ x,noOut _ _ y] at h
    exact A.causal x hx y hy h

def realize (S : Stopping n k) : Algorithm n k where
  ask := S.tree
  stop := S.t
  out h := (S.dec h.length h).filter fun x => S.ok x = true
  law h := ⟨(filter_subset _ _).trans ((S.valid h.length).1 h).1,
    (card_filter_le _ _).trans ((S.valid h.length).1 h).2⟩
  causal x hx y hy h := by
    apply S.causal x hx y hy
    rw [noOut _ _ x,noOut _ _ y]
    exact h
theorem traceLength (A : Plan n) (x : Row n) (m : ℕ) (h : List ℕ) :
    (run A x m h).length = m := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih => simp [run,ih]
theorem realizeWins (S : Stopping n k) (x : Row n) (hx : x ∈ layer n k) :
    win (realize S) x ↔ S.ok x = true := by
  simp only [win,realize,trace,traceLength,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have he := (membership hx _ _ (S.valid (S.t x))).mp (S.early (S.t x) x hx h le_rfl)
  rw [noOut] at he
  exact he
open Classical in
def earned (A : Algorithm n k) (x : Row n) : ℝ := if win A x then 1 else 0
def FinTrials (n k : ℕ) (worst : Bool) (ρ C : ℝ) :=
  ∃ (I : Type) (_inst : Fintype I) (w : I → ℝ) (A : I → Algorithm n k),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    ρ ≤ ∑ i, w i * avg (layer n k) (earned (A i)) ∧
    (∑ i, w i * avg (layer n k) (fun x => ((A i).stop x : ℝ))) ≤ C ∧
    (worst = true → ∀ x ∈ layer n k,
      ρ ≤ ∑ i, w i * earned (A i) x ∧ (∑ i, w i * ((A i).stop x:ℝ)) ≤ C)
def Trials (n k : ℕ) (worst : Bool) (ρ C : ℝ) :=
  ∃ (Ω : Type) (_M : MeasurableSpace Ω) (μ : Measure Ω) (_P : IsProbabilityMeasure μ)
    (A : Ω → Algorithm n k) (T : Row n → ℝ),
    (∀ x ∈ layer n k, MeasurableSet {ω | win (A ω) x}) ∧
    (∀ m x, x ∈ layer n k → MeasurableSet {ω | m < (A ω).stop x}) ∧
    (∀ x ∈ layer n k, 0 ≤ T x ∧ (∫⁻ ω, ((A ω).stop x : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (T x)) ∧
    ρ ≤ avg (layer n k) (fun x => μ.real {ω | win (A ω) x}) ∧
    avg (layer n k) T ≤ C ∧ (worst = true → ∀ x ∈ layer n k,
      ρ ≤ μ.real {ω | win (A ω) x} ∧ T x ≤ C)
variable {worst : Bool} {ρ C : ℝ}
theorem trialIff : Trials n k worst ρ C ↔ Measured n k worst ρ C := by
  classical
  constructor
  · rintro ⟨Ω,I,μ,p,A,T,hs,hm,ht,hp,hc,hw⟩
    refine ⟨Ω,I,μ,p,fun ω => certify (A ω),T,?_,hm,?_,?_,?_,hc,?_⟩
    · simpa [certify] using hs
    · intro m x hx
      have e : {ω | hits m 0 ⟨(certify (A ω)).tree,(certify (A ω)).dec m⟩ x} =
          {ω | win (A ω) x} ∩ {ω | m < (A ω).stop x}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff,not_lt]
        exact earlyExact (A ω) m x hx
      rw [e];exact (hs x hx).inter (hm m x hx).compl
    · intro x hx
      exact (costIff μ (fun ω => (A ω).stop x) (fun j => hm j x hx) _).mpr (ht x hx)
    · simpa [certify] using hp
    · simpa [certify] using hw
  · rintro ⟨Ω,I,μ,p,S,T,hs,hm,_,ht,hp,hc,hw⟩
    have e (x) (hx : x ∈ layer n k) :
        {ω | win (realize (S ω)) x} = {ω | (S ω).ok x = true} :=
      Set.ext fun ω => realizeWins (S ω) x hx
    refine ⟨Ω,I,μ,p,fun ω => realize (S ω),T,?_,hm,?_,?_,hc,?_⟩
    · intro x hx;rw [e x hx];exact hs x hx
    · intro x hx
      exact (costIff μ (fun ω => (S ω).t x) (fun j => hm j x hx) _).mp (ht x hx)
    · unfold avg at hp ⊢
      rw [sum_congr rfl (g := fun x => μ.real {ω | (S ω).ok x = true})
        (fun x hx => congrArg μ.real (e x hx))]
      exact hp
    · intro w x hx;rw [e x hx];exact hw w x hx
theorem finiteIff : FinTrials n k worst ρ C ↔ FiniteFeasible n k worst ρ C := by
  classical
  constructor
  · rintro ⟨I,F,w,A,hw,sw,hp,hc,h⟩
    refine ⟨I,F,w,fun i => certify (A i),hw,sw,?_,hc,?_⟩
    · have eq (i : I) : reward (certify (A i)) = earned (A i) := by
        funext x; simp [reward,certify,earned]
      simp_rw [eq];exact hp
    · simpa [certify,reward,earned,time] using h
  · rintro ⟨I,F,w,S,hw,sw,hp,hc,h⟩
    have e (i : I) (x) (hx : x ∈ layer n k) : earned (realize (S i)) x = reward (S i) x := by
      simp [earned,reward,realizeWins _ x hx]
    refine ⟨I,F,w,fun i => realize (S i),hw,sw,?_,hc,?_⟩
    · apply hp.trans_eq
      apply sum_congr rfl;intro i _
      unfold avg
      rw [sum_congr rfl (fun x hx => (e i x hx).symm)]
    · intro t x hx; simp_rw [fun i => e i x hx];exact h t x hx

theorem algorithmIff : (FinTrials n k worst ρ C ∨ Trials n k worst ρ C) ↔
    Feasible n k worst ρ C := or_congr finiteIff trialIff
#print axioms tailIntegral
#print axioms costIff
#print axioms earlyExact
#print axioms realizeWins
#print axioms algorithmIff
def AlgorithmCosts (F : QGT.Rate.Family) (w : Bool) (r : ℝ) (i : ℕ) :=
  {v : ℝ | ∃ C, (FinTrials (F.n i) (F.k i) w r C ∨ Trials (F.n i) (F.k i) w r C) ∧
    v = C / QGT.Design.scale F i}
theorem actualExpectedCost (F : QGT.Rate.Family) (w : Bool)
    {r : ℝ} (hp : 0 < r) (hu : r ≤ 1) :
    Tendsto (fun i => sInf (AlgorithmCosts F w r i)) atTop (𝓝 (2*r)) := by
  have e : AlgorithmCosts F w r = CostSet F w r := by
    funext i
    ext v
    simp only [AlgorithmCosts,CostSet,Set.mem_ofPred_eq,algorithmIff]
  rw [e]
  exact expectedCost F w hp hu
#print axioms actualExpectedCost
end
end QGT.Sym
