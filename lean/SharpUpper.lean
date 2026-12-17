import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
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
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.Powerset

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

theorem smallChoose {j : ℕ} {H : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (hj : 64*j ≤ k) (eh : log (n.choose k:ℝ) = H) (lo : (k:ℝ)*log 2 ≤ H) :
    log (n.choose j:ℝ) ≤ H/3 := by
  have kp : (0:ℝ) < k := by positivity
  have np : 0 < n := by omega
  have cp := Nat.choose_pos (show j ≤ n by omega)
  let x := (k:ℝ)/(64*n)
  have xp : 0 < x := by unfold x; positivity
  have xu : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : k ≤ 64*n)
  have bound : x^j * (n.choose j:ℝ) ≤ (x+1)^n := by
    rw [add_pow]
    have h := single_le_sum (s := range (n+1))
      (f := fun m => x^m * (1:ℝ)^(n-m) * n.choose m)
      (fun _ _ => by positivity) (mem_range.mpr (by omega : j < n+1))
    simpa using h
  have h := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  have xmax : (n:ℝ)*log (x+1) ≤ k/64 := by
    have e : (n:ℝ)*x = k/64 := by unfold x; field_simp
    linarith only [e,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < x+1 by positivity)) (Nat.cast_nonneg (α := ℝ) n)]
  have u : log (x⁻¹) ≤ 7*log 2 + log (↑(n/k):ℝ) := by
    have dp : 2 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
    have pos : (0:ℝ) < ↑(n/k) := by exact_mod_cast (show 0 < n/k by omega)
    have a : x⁻¹ ≤ (2:ℝ)^7 * ↑(n/k) := by
      unfold x
      rw [inv_div,div_le_iff₀ kp]
      have lt := Nat.lt_div_mul_add (a := n) hk
      have mul := Nat.mul_le_mul_right k dp
      exact_mod_cast (by rw [Nat.mul_assoc]; omega : 64*n ≤ 2^7*(n/k)*k)
    have e := log_le_log (inv_pos.mpr xp) a
    rw [log_mul (by positivity) pos.ne',log_pow] at e
    norm_num at e
    rw [log_inv]
    exact e
  have bb : (k:ℝ)*log (↑(n/k):ℝ) ≤ H := by
    have l := lowerBinom k (n/k)
    have dp : 2 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
    have pos : (0:ℝ) < ↑(n/k) := by exact_mod_cast (show 0 < n/k by omega)
    have a : (↑(n/k):ℝ)^k ≤ n.choose k := by
      exact_mod_cast l.trans (Nat.choose_le_choose k (Nat.mul_div_le n k))
    have b := log_le_log (by positivity) a
    rw [log_pow,eh] at b
    exact b
  rw [log_inv] at u
  have l : (64:ℝ)*j ≤ k := by exact_mod_cast hj
  have w := mul_le_mul_of_nonneg_right l (neg_nonneg.mpr (log_nonpos xp.le xu))
  linarith only [h,xmax,w,bb,lo,mul_le_mul_of_nonneg_left u kp.le,
    mul_le_mul_of_nonneg_left logTwo kp.le]

theorem intermediate {j : ℕ} {H t : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (hj : 64*j ≤ k) (eh : log (n.choose k:ℝ) = H) (lo : (k:ℝ)*log 2 ≤ H)
    (ht : 100 ≤ t) (et : log k = t) (hs : 30*log t ≤ t) (big : 20*t ≤ (k:ℝ))
    (hq : 2*H ≤ q*t) (far : (k:ℝ) < j*t^3) :
    (n.choose j:ℝ)^2 * central j^q ≤ exp (-1)/k := by
  have tp : 0 < t := by linarith
  have c := smallChoose hk hn hj eh lo
  have lp : 0 < central j := by unfold central; exact div_pos (by exact_mod_cast Nat.centralBinom_pos j) (by positivity)
  have z := Nat.choose_pos (show j ≤ n by omega)
  have a := log_le_log (by positivity) (central_sq j)
  rw [log_mul (by positivity) (by positivity),log_pow,log_one] at a
  norm_num at a
  have jp : 0 < (j:ℝ) := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ t^3 by positivity)]
  have e := log_le_log (by positivity) far.le
  rw [log_mul (by positivity) (by positivity),log_pow,et] at e
  norm_num at e
  have w : log (central j) ≤ -9*t/20 := by
    linarith [log_le_log jp (by linarith : (j:ℝ) ≤ 2*j+1)]
  rw [le_div_iff₀ (by positivity : (0:ℝ)<k),← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,et]
  push_cast
  linarith only [c,lo,ht,big,hq,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_left logTwo (by positivity : (0:ℝ) ≤ k)]

theorem shortSharp {t H : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (ht : 100 ≤ t) (et : log k = t) (eh : log (n.choose k : ℝ) = H)
    (big : 20*t ≤ (k:ℝ)) (ed : D = k/64) (hs : 30*log t ≤ t) (hq : 2*H ≤ q*t) :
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
  have dk : (D:ℝ) ≤ k := by exact_mod_cast (by omega : D ≤ k)
  have est (i) (hi : i ∈ range D) :
      (n.choose (i+1) : ℝ)^2 * central (i+1)^q ≤ exp (-1)/k := by
    have jl : ((i+1:ℕ):ℝ) ≤ D := by exact_mod_cast (show i+1 ≤ D from mem_range.mp hi)
    by_cases small : ((i+1:ℕ):ℝ)*t^3 ≤ k
    case neg => exact intermediate hk hn (by have := mem_range.mp hi; omega) eh low ht et hs big hq (lt_of_not_ge small)
    have non : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast np)
    let R := 3 * ((i+1:ℕ):ℝ) * log n
    have eb : R * t^3 ≤ 15 * t * H := by
      have j3 := small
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

theorem manySharp {t H : ℝ} (hk : 0 < k) (ht : 100 ≤ t) (et : log k = t)
    (hl : 10 ≤ log t) (hp : 100 ≤ H) (eh : log (n.choose k : ℝ) = H)
    (hn : k ≤ n) (rl : 10*t ≤ 31*(r:ℝ)) (hq : 2*H ≤ q*(t-log t-8))
    (bk : (k:ℝ) ≤ (2*↑(D/r/2)+1)*(32*t)) :
    (n.choose k : ℝ)^(r+1) * (central (D/r/2)^r)^q < 1/2 := by
  let s := D/r/2
  let a := (t-log (32*t))/2
  have tp : 0 < t := by linarith
  have low : exp (2*a) ≤ 2*(s:ℝ)+1 := by
    unfold a
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      exp_sub,show exp t = (k:ℝ) by rw [← et,exp_log (by positivity)],exp_log (by positivity)]
    exact (div_le_iff₀ (by positivity : 0 < 32*t)).mpr bk
  have cp : 0 ≤ central s := by unfold central; positivity
  have cb : central s ≤ exp (-a) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    apply (sq_le_sq₀ (mul_nonneg cp (exp_pos _).le) zero_le_one).mp
    rw [mul_pow,one_pow,sq (exp a),← exp_add,← two_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right low (sq_nonneg _)).trans (central_sq s)
  have count : (n.choose k:ℝ)^(r+1) = exp (↑(r+1:ℕ)*H) := by
    have pos := Nat.choose_pos hn
    rw [exp_nat_mul,← eh,exp_log (by positivity)]
  have h1 : 2*H ≤ (q:ℝ)*t := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have le : log (32*t) ≤ log t + 4 := by
    have b : log 32 ≤ 4 := by
      rw [show (32:ℝ)=2^5 by norm_num,log_pow]
      norm_num
      linarith [lnTwoBounds.1]
    rw [log_mul (by norm_num) tp.ne']
    linarith
  have gain : H + 1 ≤ 2*(q:ℝ)*r := by
    linarith only [hp,h1,mul_le_mul_of_nonneg_left rl (Nat.cast_nonneg (α := ℝ) q)]
  rw [count]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg cp r) (pow_le_pow_left₀ cp cb r) q) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply lt_of_le_of_lt _ small_exp
  apply exp_le_exp.mpr
  unfold a
  push_cast
  linarith only [gain,mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (q:ℝ)*r),mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (r:ℝ))]

theorem strongBudget {t H : ℝ} (hk : 0 < k) (hn : 2*k ≤ n) (ht : 100 ≤ t)
    (et : log k = t) (eh : log (n.choose k:ℝ) = H) (hl : 10 ≤ log t)
    (hs : 30*log t ≤ t) (hq : 2*H ≤ q*(t-log t-8)) :
    designs n k q := by
  let D := k/64
  let r := ⌊t/3⌋₊
  have tp : 0 < t := by linarith
  have kp : (0:ℝ) < k := by positivity
  have big : 200*t ≤ (k:ℝ) := by
    have t2 : t^2 ≤ (k:ℝ) := by
      rw [← log_le_log_iff (by positivity) kp,et,log_pow]
      norm_num
      linarith
    nlinarith
  have ru : (r:ℝ) ≤ t/3 := Nat.floor_le (by positivity)
  have rl : t/3 < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have rp : 1 ≤ r := by exact_mod_cast (by linarith : (1:ℝ) ≤ r)
  have d1 : (k:ℝ) < ((D:ℝ)+1)*64 := by
    exact_mod_cast (by unfold D; omega : k < (D+1)*64)
  have dr : 2*r ≤ D := by exact_mod_cast (by linarith : (2:ℝ)*r ≤ D)
  have rd : r ≤ D := by omega
  have bk : (k:ℝ) ≤ (2*↑(D/r/2)+1)*(32*t) := by
    have b := (Nat.le_div_iff_mul_le rp).mpr dr
    have h : 2*(D+1) ≤ 3*(2*(D/r/2)+1)*r := by
      have e := Nat.lt_div_mul_add (a := D) rp
      have a := Nat.mul_le_mul_right r (show 2*(D/r+1) ≤ 3*(2*(D/r/2)+1) by omega)
      rw [Nat.mul_assoc,Nat.add_mul,one_mul] at a
      omega
    have hh : (2:ℝ)*(D+1) ≤ 3*(2*↑(D/r/2)+1)*r := by exact_mod_cast h
    linarith only [d1,hh,mul_le_mul_of_nonneg_left ru (by positivity : (0:ℝ) ≤ 2*↑(D/r/2)+1)]
  have gap : ((2^(r-1))^2+1)^2 ≤ D := by
    let y := (2:ℝ)^(r-1)
    have yp : 1 ≤ y := one_le_pow₀ (by norm_num)
    have yp' : 0 < y := by linarith
    have le : 512*y^4 ≤ (k:ℝ) := by
      rw [← log_le_log_iff (by positivity) kp,et,log_mul (by norm_num) (by positivity),
        show (512:ℝ)=2^9 by norm_num,log_pow,log_pow]
      unfold y
      rw [log_pow]
      push_cast
      have mr : ((r-1:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      nlinarith [lnTwoBounds.1,Nat.cast_nonneg (α := ℝ) (r-1)]
    have w : (y^2+1)^2 ≤ (D:ℝ) := by
      have a := pow_le_pow_left₀ (by positivity : 0 ≤ y^2+1) (by nlinarith : y^2+1 ≤ 2*y^2) 2
      nlinarith [one_le_pow₀ yp (n := 4)]
    unfold y at w
    exact_mod_cast w
  have small := shortSharp (D := D) (q := q) hk hn ht et eh (by linarith) rfl hs
    (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
  have low := (popLogs hk hn (by linarith)).1
  rw [eh] at low
  have hp : 100 ≤ H := by nlinarith [logTwo]
  have many := manySharp hk ht et hl hp eh (by omega) (by linarith : 10*t ≤ 31*(r:ℝ)) hq bk
  let A : Finset (Point n) := univ.filter (fun x : Point n => weight x = k)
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

/-- First batch exactly as in Theorem 2, with the last row separate. -/
theorem explicitUpper :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2*k ≤ n →
    let l := log (k:ℝ)/log 2
    let g := log l/log 2
    let H := log (n.choose k:ℝ)/log 2
    designs n k ⌈2*H/(l-g-12)⌉₊ := by
  have g : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => log (log k)/log k) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp g
  filter_upwards [eventually_ge_atTop 1,g.eventually (eventually_ge_atTop 100),
    (tendsto_log_atTop.comp g).eventually (eventually_ge_atTop 10),
    ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/30))] with k hk ht hl hs
  intro n hn l b H
  let t := log (k:ℝ)
  change 100 ≤ t at ht
  change 10 ≤ log t at hl
  change log t / t < 1/30 at hs
  have tp : 0 < t := by linarith
  have hp : 0 < log 2 := log_pos one_lt_two
  have cut : 30*log t ≤ t := by linarith [(div_lt_iff₀ tp).mp hs]
  apply strongBudget hk hn ht rfl rfl hl cut
  have a : (l-b-12)*log 2 = t-log t + log (log 2)-12*log 2 := by
    change (t/log 2-log (t/log 2)/log 2-12)*log 2 = _
    rw [log_div tp.ne' hp.ne',sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne']
    ring
  have loglog : -1 ≤ log (log 2) := by
    have h := log_le_log (by norm_num : (0:ℝ)<2⁻¹) (by linarith [logTwo] : (2:ℝ)⁻¹ ≤ log 2)
    rw [log_inv] at h
    linarith [lnTwoBounds.1]
  have den : 0 < l-b-12 := pos_of_mul_pos_left (by linarith [lnTwoBounds.1] :
    0 < (l-b-12)*log 2) hp.le
  have e := (div_le_iff₀ den).mp (Nat.le_ceil (2*H/(l-b-12)))
  have m := mul_le_mul_of_nonneg_right e hp.le
  rw [mul_assoc,mul_assoc (↑⌈2*H/(l-b-12)⌉₊:ℝ),show H * log 2 = log (n.choose k:ℝ) from div_mul_cancel₀ _ hp.ne'] at m
  apply le_trans m
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [lnTwoBounds.2,log_nonpos hp.le (by linarith [lnTwoBounds.1] : log 2 ≤ 1)]

#print axioms explicitUpper

end
end QGT.Batch
