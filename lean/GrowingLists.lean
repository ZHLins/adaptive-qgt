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
import Mathlib.Analysis.Real.Sqrt
/- Growing lists in adaptive quantitative group testing.
   Standalone proof of Proposition 1 and the companion moment estimate.
   New material and adaptations by OpenAI Codex (GPT-6). The first part
   reuses SharpUpper. The list converse extends SharpLower. All logarithms
   in the final rates are natural, which cancels in the ratios.
   Search for "theorem exactMoment" and "theorem growingLists". -/

/- Finite quantitative group testing. The group-algebra proof of Lemma 4
   and the finite design argument were developed by OpenAI Codex (GPT-6).
   Lemma 5 uses intermediate proofs by DeepSeek Harness and a completion by Codex.
   The elementary counting lemmas below come from the achievability proof.
   This standalone file is intended to be checked on its own. -/
set_option maxHeartbeats 2400000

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

end
end QGT.Batch
open Finset Lemma5 QGT.Atom Real Filter Topology
noncomputable section
namespace QGT.Batch
variable {n k q D r b j L : ℕ}

open Classical in
def tuples (D i : ℕ) (F : Finset (Point n)) := (allTuples F i).filter (good D)

lemma inTuples {F : Finset (Point n)} {x : Fin (j+1) → Point n} :
    x ∈ tuples D j F ↔ (∀ i, x i ∈ F) ∧ good D x := by
  classical
  simp only [tuples,allTuples,mem_filter,Fintype.mem_piFinset]

def volume (n D : ℕ) := ∑ i ∈ range (D+1), n.choose i

lemma volumeBound (F : Finset (Point n)) (s : Point n) (D : ℕ) :
    (F.filter fun x => hamming x s ≤ D).card ≤ volume n D := by
  let B := fun i => (univ : Finset (Fin n)).powersetCard i
  have he : volume n D = ∑ i ∈ range (D+1), (B i).card := by simp [volume,B]
  rw [he]
  refine le_trans ?_ (card_biUnion_le (s := range (D+1)) (t := B))
  apply card_le_card_of_injOn (fun x => supp (x+s))
  · intro x hx
    have a := (mem_filter.mp hx).2
    rw [hamming_eq_weight_add] at a
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le a),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  · intro x _ y _ e
    apply add_right_cancel (b := s)
    apply hamming_self_eq_zero
    change supp (x+s) = supp (y+s) at e
    rw [dist,e]
    simp

lemma nearVol (F S : Finset (Point n)) (D : ℕ) :
    (near F S D).card ≤ S.card * volume n D := by
  let B := fun s => F.filter fun x => hamming x s ≤ D
  have sub : near F S D ⊆ S.biUnion B := by
    intro x hx
    obtain ⟨a,s,hs,h⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨a,h⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using (sum_le_sum (s := S) (fun s _ => volumeBound F s D))

lemma extend (F : Finset (Point n)) (hj : j ≤ r) :
    (tuples D j F).card * F.card ≤
      (tuples D j F).card * (2^r * volume n D) + (tuples D (j+1) F).card := by
  classical
  let S := tuples D j F
  let P := S ×ˢ F
  let bad := fun p : (Fin (j+1) → Point n) × Point n => p.2 ∈ near F (affSpan p.1) D
  let sets := fun x : Fin (j+1) → Point n => ({x} : Finset _) ×ˢ near F (affSpan x) D
  have small : (P.filter bad).card ≤ S.card * (2^r * volume n D) := by
    have sub : P.filter bad ⊆ S.biUnion sets := by
      intro p hp
      obtain ⟨a,h⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨p.1,(mem_product.mp a).1,mem_product.mpr ⟨mem_singleton_self _,h⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    have h (x) (_ : x ∈ S) : (sets x).card ≤ 2^r * volume n D := by
      simp only [sets,card_product,card_singleton,one_mul]
      exact (nearVol F _ _).trans (Nat.mul_le_mul_right _
        ((affSpan_card_le x).trans (Nat.pow_le_pow_right (by decide) hj)))
    simpa using sum_le_sum h
  have large : (P.filter (fun p => ¬bad p)).card ≤ (tuples D (j+1) F).card := by
    apply card_le_card_of_injOn (fun p => (Fin.snoc p.1 p.2 : Fin (j+2) → Point n))
    · rintro ⟨x,y⟩ hp
      obtain ⟨h,far⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hx1,hx2⟩ := inTuples.mp hx
      apply inTuples.mpr
      refine ⟨?_,good_snoc hx2 ?_⟩
      · intro i
        obtain ⟨u,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · simpa using hx1 u
        · simpa using hy
      · intro s hs
        exact lt_of_not_ge fun he => far (mem_filter.mpr ⟨hy,s,hs,he⟩)
    · intro x _ y _ e
      apply Prod.ext
      · funext i
        simpa using congrFun e i.castSucc
      · simpa using congrFun e (Fin.last (j+1))
  have e := card_filter_add_card_filter_not (s := P) bad
  rw [show P.card = S.card * F.card from card_product _ _] at e
  exact e ▸ Nat.add_le_add small large

lemma prepared {x : Fin (j+1) → Point n} (hj : 1 ≤ j) (h : b*j ≤ D)
    (good : good D x) : rich (b*j) x := by
  unfold rich
  rw [Nat.mul_div_cancel _ hj]
  obtain ⟨S,hs,dis⟩ := exists_disjoint_bases (modMatrix x)
    (good_modMatrix_robust good) h
  refine ⟨S,dis,?_⟩
  intro t
  obtain ⟨card,lin⟩ := hs t
  refine ⟨card,?_⟩
  let e : Fin j ≃ S t := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])).symm
  let B : Matrix (Fin j) (Fin j) ℤ := fun i j => intMatrix x i (e j).val
  have m : LinearIndependent F2 (B.map (Int.castRingHom F2)).col := by
    have l := lin.comp e e.injective
    change LinearIndependent F2 (fun j : Fin j => (modMatrix x).col (e j).val) at l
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
      (fun u : S t => fun i : Fin j => ((intMatrix x i u : ℤ) : ℝ)) := by
    funext j i
    change (Int.castRingHom ℝ) (intMatrix x i (e (e.symm j)).val) = _
    rw [e.apply_symm_apply]
    rfl
  rw [eq] at undo
  exact undo

lemma atomExp {a : ℝ} (h : exp (2*a) ≤ (b:ℝ)) :
    central (b/2) ≤ exp (-a) := by
  have cp : 0 ≤ central (b/2) := by unfold central; positivity
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply (sq_le_sq₀ (mul_nonneg cp (exp_pos _).le) zero_le_one).mp
  rw [mul_pow,one_pow,sq (exp a),← exp_add,← two_mul,mul_comm]
  have u : (b:ℝ) ≤ 2*(↑(b/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : b ≤ 2*(b/2)+1)
  exact (mul_le_mul_of_nonneg_right (h.trans u) (sq_nonneg _)).trans (central_sq _)

abbrev Tests (n q : ℕ) := MatrixRows (Fin n) q
def sizeT (n q : ℕ) : ℝ := Fintype.card (Tests n q)
lemma sizePos (n q : ℕ) : 0 < sizeT n q := by
  unfold sizeT
  exact_mod_cast Fintype.card_pos

def hits (A : Finset (Point n)) (M : Tests n q) := A.image (batch M)

lemma initial (A : Finset (Point n)) (q : ℕ) {a : ℝ} (hb : exp (2*a) ≤ (b:ℝ))
    (hd : b*j ≤ D) :
    (∑ M : Tests n q, ∑ y ∈ hits A M, ((tuples D j (fiber A M y)).card:ℝ)) ≤
    sizeT n q * A.card * ((A.card:ℝ)*exp (-(q:ℝ)*a))^j := by
  classical
  let S := tuples D j A
  have per (M : Tests n q) :
      (∑ y ∈ hits A M, ((tuples D j (fiber A M y)).card:ℝ)) ≤
      ∑ x ∈ S, if M ∈ rows q (vanish x) then (1:ℝ) else 0 := by
    let T := S.filter (fun x => M ∈ rows q (vanish x))
    let f := fun x : Fin (j+1) → Point n => batch M (x 0)
    have hm (x) (h : x ∈ T) : f x ∈ hits A M :=
      mem_image_of_mem _ ((inTuples.mp (mem_filter.mp h).1).1 0)
    rw [sum_boole]
    change _ ≤ (T.card:ℝ)
    have he : (T.card:ℝ) = ∑ x ∈ T, (1:ℝ) := by simp
    rw [he,← sum_fiberwise_of_maps_to hm]
    apply sum_le_sum
    intro y _
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨u,g⟩ := inTuples.mp hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨inTuples.mpr ⟨fun i =>
      (mem_filter.mp (u i)).1,g⟩,Fintype.mem_piFinset.mpr ?_⟩,(mem_filter.mp (u 0)).2⟩
    intro t
    refine mem_filter.mpr ⟨mem_univ _,bit_zero x (M t) ?_⟩
    intro i
    exact congrFun (((mem_filter.mp (u i.succ)).2).trans (mem_filter.mp (u 0)).2.symm) t
  have one (x) (hx : x ∈ S) :
      (∑ M : Tests n q, if M ∈ rows q (vanish x) then (1:ℝ) else 0) ≤
        sizeT n q * exp (-(q:ℝ)*a)^j := by
    rw [sum_boole,show (univ.filter fun M => M ∈ rows q (vanish x)) =
      rows q (vanish x) by ext; simp,mul_comm]
    apply (div_le_iff₀ (sizePos n q)).mp
    change mass (rows q (vanish x)) ≤ _
    rw [rows_mass,show -(q:ℝ)*a = q*(-a) by ring,exp_nat_mul,← pow_mul, Nat.mul_comm q j,pow_mul]
    apply pow_le_pow_left₀ (by unfold mass; positivity)
    by_cases hj : j = 0
    · rw [show exp (-a)^j = 1 by rw [hj,pow_zero]]
      unfold mass
      exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
    have bp : 1 ≤ b := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.cast_zero] at hb;exact (exp_pos _).not_ge hb)
    have he := rowMass x (by omega) (Nat.le_mul_of_pos_left _ bp)
      (prepared (by omega) hd (inTuples.mp hx).2)
    rw [Nat.mul_div_cancel _ (show 0 < j by omega)] at he
    exact he.trans (pow_le_pow_left₀ (by unfold central; positivity) (atomExp hb) _)
  refine (sum_le_sum (fun M _ => per M)).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ one).trans ?_
  rw [nsmul_eq_mul]
  have sz : S.card ≤ A.card^(j+1) := (card_filter_le _ _).trans_eq
    (Fintype.card_piFinset_const _ _)
  have ss : (S.card:ℝ) ≤ (A.card:ℝ)^(j+1) := by exact_mod_cast sz
  apply (mul_le_mul_of_nonneg_right ss (by have := sizePos n q; positivity)).trans
  exact le_of_eq (by ring)

def tally (A : Finset (Point n)) (q D j d : ℕ) :=
  ∑ M : Tests n q, ∑ y ∈ hits A M,
    ((tuples D j (fiber A M y)).card:ℝ) * ((fiber A M y).card:ℝ)^d

lemma momentAux (A : Finset (Point n)) (q : ℕ) {a : ℝ} (hb : exp (2*a) ≤ (b:ℝ))
    (hd : b*r ≤ D) (d : ℕ) (hj : j+d ≤ r) :
    tally A q D j d ≤ sizeT n q * A.card * ((A.card:ℝ)*exp (-(q:ℝ)*a))^j *
      ((2:ℝ)^r * volume n D + A.card*exp (-(q:ℝ)*a))^d := by
  induction d generalizing j with
  | zero =>
    simpa [tally] using initial A q hb ((Nat.mul_le_mul_left b (show j ≤ r by omega)).trans hd)
  | succ d ih =>
    let K := (2:ℝ)^r * volume n D
    have ineq (F : Finset (Point n)) :
        ((tuples D j F).card:ℝ) * (F.card:ℝ)^(d+1) ≤
          K * (((tuples D j F).card:ℝ) * (F.card:ℝ)^d) +
          ((tuples D (j+1) F).card:ℝ) * (F.card:ℝ)^d := by
      have he : ((tuples D j F).card:ℝ) * F.card ≤
          ((tuples D j F).card:ℝ) * K + (tuples D (j+1) F).card := by
        unfold K
        exact_mod_cast extend (D := D) F (show j ≤ r by omega)
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (F.card:ℝ)^d by positivity)]
    have e : tally A q D j (d+1) ≤ K * tally A q D j d + tally A q D (j+1) d := by
      unfold tally
      simp only [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun M _ => sum_le_sum fun y _ => ineq _
    refine e.trans ((add_le_add (mul_le_mul_of_nonneg_left
      (ih (j := j) (by omega)) (show 0 ≤ K by unfold K; positivity))
      (ih (j := j+1) (by omega))).trans ?_)
    unfold K
    exact le_of_eq (by ring)

def powers (A : Finset (Point n)) (r : ℕ) (M : Tests n q) :=
  ∑ y ∈ hits A M, ((fiber A M y).card:ℝ)^(r+1)

theorem moment (A : Finset (Point n)) (q : ℕ) {a : ℝ} (hb : exp (2*a) ≤ (b:ℝ))
    (hd : b*r ≤ D) :
    (∑ M : Tests n q, powers A r M) / sizeT n q ≤
      A.card * ((2:ℝ)^r * volume n D + A.card*exp (-(q:ℝ)*a))^r := by
  have one (F : Finset (Point n)) : F.card ≤ (tuples D 0 F).card := by
    apply card_le_card_of_injOn (fun x _ => x)
    · intro x hx
      refine inTuples.mpr ⟨fun _ => hx,?_⟩
      intro u hu
      exact (hu (by funext i;exact Fin.elim0 i)).elim
    · intro x _ y _ e
      exact congrFun e 0
  rw [div_le_iff₀ (sizePos n q),mul_comm _ (sizeT n q),← mul_assoc]
  have e := momentAux (j := 0) A q hb hd r (by omega)
  rw [pow_zero,mul_one] at e
  refine le_trans ?_ e
  unfold powers tally
  refine sum_le_sum fun M _ => sum_le_sum fun y _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (one _)) (by positivity)

theorem exactMoment (A : Finset (Point n)) (q : ℕ) (hb : 0 < b) (hd : b*r ≤ D) :
    (∑ M : Tests n q, powers A r M) / sizeT n q ≤
      A.card * ((2:ℝ)^r * volume n D + A.card*exp (-(q:ℝ)* (log b/2)))^r :=
  moment A q (b := b) (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_log (by positivity)]) hd

def Layer (n k : ℕ) := univ.filter (fun x : Point n => weight x = k)
def fits (n k L q : ℕ) := ∃ M : Tests n q, ∀ y, (fiber (Layer n k) M y).card ≤ L

lemma layerBound (n k : ℕ) : (Layer n k).card ≤ n.choose k := by
  let B := (univ : Finset (Fin n)).powersetCard k
  have sz : B.card = n.choose k := by simp [B]
  rw [← sz]
  apply Finset.card_le_card_of_injOn supp
  · exact fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  · intro x _ z _ h
    apply hamming_self_eq_zero
    rw [dist,h]
    simp

lemma fromMoment {a : ℝ} (hb : exp (2*a) ≤ (b:ℝ)) (hd : b*r ≤ D)
    (small : (n.choose k:ℝ) * ((2:ℝ)^r * volume n D + n.choose k*exp (-(q:ℝ)*a))^r <
      (L:ℝ)^(r+1)) : fits n k L q := by
  let A := Layer n k
  have c : (A.card:ℝ) ≤ n.choose k := by exact_mod_cast layerBound n k
  have h := moment A q hb hd
  have av : (∑ M : Tests n q, powers A r M) / sizeT n q < (L:ℝ)^(r+1) := by
    refine lt_of_le_of_lt (h.trans ?_) small
    exact mul_le_mul c (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right c (exp_pos _).le)) _) (by positivity) (by positivity)
  unfold fits
  by_contra! bad
  apply (not_le.mpr ((div_lt_iff₀ (sizePos n q)).mp av))
  have low (M : Tests n q) (_ : M ∈ univ) : (L:ℝ)^(r+1) ≤ powers A r M := by
    obtain ⟨y,hy⟩ := bad M
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le L |>.trans_lt hy)
    have mem : y ∈ hits A M := mem_image.mpr ⟨x,mem_filter.mp hx⟩
    refine le_trans ?_ (single_le_sum (f := fun z => ((fiber A M z).card:ℝ)^(r+1))
      (fun _ _ => by positivity) mem)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hy.le) _
  have s := sum_le_sum low
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at s
  exact s

#print axioms exactMoment

end QGT.Batch
end

namespace QGT.Batch
open Finset Real Filter Topology Lemma5 QGT.Atom
noncomputable section
variable {n k r b D q L : ℕ} {t H c u : ℝ}

lemma huge (hk : 0 < k) (ht : 100 ≤ t) (et : log k = t)
    (hs : 30*log t ≤ t) : t^4 ≤ (k:ℝ) := by
  have tp : 0 < t := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity : (0:ℝ)<k),et,log_pow]
  push_cast
  linarith

lemma scales (hk : 0 < k) (ht : 100 ≤ t) (et : log k = t)
    (hs : 30*log t ≤ t) (hr : 2*(r:ℝ) ≤ t) :
    ∃ b : ℕ, 0 < b ∧ exp (2*((t-4*log t)/2)) ≤ (b:ℝ) ∧
      (↑(b*r:ℕ):ℝ)*t^3 ≤ k := by
  have tp : 0 < t := by linarith
  let b := ⌈(k:ℝ)/t^4⌉₊
  have le : (k:ℝ)/t^4 ≤ b := Nat.le_ceil _
  have pos := lt_of_lt_of_le (by positivity : (0:ℝ)<k/t^4) le
  refine ⟨b,by exact_mod_cast pos,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),exp_sub,
        show exp t = (k:ℝ) by rw [← et,exp_log (by positivity)],
        show 4*log t = ↑(4:ℕ)*log t by norm_num,exp_nat_mul,exp_log tp]
    exact le
  · have up : (b:ℝ) ≤ (k:ℝ)/t^4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have m := mul_le_mul_of_nonneg_right up (by positivity : 0 ≤ t^4)
    rw [add_mul,div_mul_cancel₀ _ (by positivity : t^4 ≠ 0)] at m
    rw [Nat.cast_mul]
    linarith only [m,huge hk ht et hs,mul_le_mul_of_nonneg_left hr
      (show 0 ≤ (b:ℝ)*t^3 by positivity)]

lemma volumeSmall (hk : 0 < k) (hn : 2*k ≤ n) (ht : 100 ≤ t) (et : log k = t)
    (eh : log (n.choose k:ℝ) = H) (hp : 0 < H)
    (hd : 1 ≤ D) (ds : (D:ℝ)*t^3 ≤ k) (hr : (r:ℝ) ≤ t)
    (th : t*t ≤ H) (hu : 2/t ≤ u) :
    (2:ℝ)^r * volume n D ≤ exp (u*H) := by
  have tp : 0 < t := by linarith
  have np : 0 < n := by omega
  have big : 64 ≤ t^3 := by nlinarith [show 100^3 ≤ t^3 from pow_le_pow_left₀ (by norm_num) ht 3]
  have dk : D ≤ k := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) D] : (D:ℝ) ≤ k)
  have ub : volume n D ≤ n^(D+D) := by
    unfold volume
    have le (i) (hi : i ∈ range (D+1)) : n.choose i ≤ n^D :=
      (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right np
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    apply le_trans (sum_le_card_nsmul _ _ _ le)
    rw [card_range,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ ((show D+1 ≤ n by omega).trans
      (le_self_pow₀ np (by omega : D ≠ 0)))
  have h : (volume n D:ℝ) ≤ (n:ℝ)^(D+D) := by exact_mod_cast ub
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^r)).trans
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul (by positivity)
    (by positivity),log_pow,log_pow,Nat.cast_add]
  have high := (popLogs hk hn (by linarith)).2
  rw [et,eh] at high
  have five : 2/log 2 + 1 ≤ 5 := by
    have : 2/log 2 ≤ (4:ℝ) := (div_le_iff₀ (by linarith [logTwo] : 0 < log 2)).mpr
      (by linarith [logTwo])
    linarith
  have z : (D:ℝ)*log n*t^3 ≤ 5*t*H := by
    have ln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast np)
    linarith only [high,mul_le_mul_of_nonneg_right ds ln,
      mul_le_mul_of_nonneg_right five (show 0 ≤ t*H by positivity)]
  have zz : 2*(D:ℝ)*log n*t ≤ H := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < t^2)
    linarith only [z,mul_le_mul_of_nonneg_right (show 10 ≤ t by linarith)
      (show 0 ≤ t*H by positivity)]
  apply le_of_mul_le_mul_right _ tp
  have rt : r*log 2 ≤ t := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r,lnTwoBounds.1]
  linarith only [zz,th,mul_le_mul_of_nonneg_right rt tp.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp hu) hp.le]

lemma decay (hk : 0 < k) (hn : 2*k ≤ n) (ht : 100 ≤ t)
    (eh : log (n.choose k:ℝ) = H) (hp : 0 < H)
    (hs : 30*log t ≤ t) (hq : c*H ≤ (q:ℝ)*t)
    (hu : 1-c*(1-4*(log t/t))/2 ≤ u) :
    (n.choose k:ℝ)*exp (-(q:ℝ)*((t-4*log t)/2)) ≤ exp (u*H) := by
  have tp : 0 < t := by linarith
  have cp := Nat.choose_pos (show k ≤ n by omega)
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity)
    (by positivity),eh,log_exp,log_exp]
  have e := mul_le_mul_of_nonneg_right hu tp.le
  rw [show (1-c*(1-4*(log t/t))/2)*t = t-c*(t-4*log t)/2 by field_simp] at e
  apply le_of_mul_le_mul_right _ tp
  linarith only [mul_le_mul_of_nonneg_right e hp.le,
    mul_le_mul_of_nonneg_right hq (show 0 ≤ t-4*log t by linarith)]

lemma positive (hk : 0 < k) (hn : 2*k ≤ n) (ht : 100 ≤ t) (et : log k = t)
    (eh : log (n.choose k:ℝ) = H) (hp : 0 < H) (hs : 30*log t ≤ t)
    (th : t*t ≤ H) (hr : 2*(r:ℝ) ≤ t) (rp : 1 ≤ r)
    (hq : c*H ≤ (q:ℝ)*t) (hu : 1-c*(1-4*(log t/t))/2 ≤ u)
    (pu : 2/t ≤ u) (hL : 0 < L)
    (gap : 1+(r:ℝ)*(u+1/t) < ((r:ℝ)+1)*(log (L:ℝ)/H)) : fits n k L q := by
  have tp : 0 < t := by linarith
  have h1 : t ≤ H := by nlinarith
  obtain ⟨b,bp,hb,ds⟩ := scales hk ht et hs hr
  have rd : 1 ≤ b*r := Nat.mul_pos bp rp
  have v := volumeSmall hk hn ht et eh hp rd ds (show (r:ℝ) ≤ t by linarith) th pu
  have e := decay hk hn ht eh hp hs hq hu
  have f : (2:ℝ)^r * volume n (b*r) + n.choose k*exp (-(q:ℝ)*((t-4*log t)/2)) ≤
      exp ((u+1/t)*H) := by
    apply (add_le_add v e).trans
    rw [← two_mul,← log_le_log_iff (by positivity) (exp_pos _),log_mul
      (by norm_num) (by positivity),log_exp,log_exp,add_mul,one_div,inv_mul_eq_div]
    linarith [lnTwoBounds.1, (le_div_iff₀ tp).mpr (show 1*t ≤ H by linarith)]
  apply fromMoment (q := q) (r := r) hb (le_refl (b*r))
  have cp := Nat.choose_pos (show k ≤ n by omega)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) f r) (Nat.cast_nonneg _)) ?_
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),eh,log_pow,log_pow,log_exp,Nat.cast_add,Nat.cast_one]
  have z := mul_lt_mul_of_pos_right gap hp
  rw [mul_assoc ((r:ℝ)+1),div_mul_cancel₀ _ hp.ne'] at z
  linarith

lemma zeroRate (hk : 0 < k) (hn : 2*k ≤ n) (ht : 100 ≤ t) (et : log k = t)
    (eh : log (n.choose k:ℝ) = H) (hp : 0 < H) (hs : 30*log t ≤ t)
    (hr : 2*(r:ℝ) ≤ t) (rp : 1 ≤ r) (hc : 2 ≤ c)
    (hq : c*H ≤ (q:ℝ)*t) (hu : 1-c*(1-4*(log t/t))/2 ≤ u)
    (hL : 2^(r-1) ≤ L) (gap : 1+(r:ℝ)*u < -(1/t)) (h1 : t ≤ H) :
    fits n k L q := by
  have tp : 0 < t := by linarith
  obtain ⟨b,bp,hb,ds⟩ := scales hk ht et hs hr
  let D := b*r
  have rd : r ≤ D := Nat.le_mul_of_pos_left _ bp
  have dk : D ≤ k/64 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 64)).mpr
    have big : 64 ≤ t^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) ht 3]
    exact_mod_cast ((mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) D)).trans ds)
  have big : 20*t ≤ (k:ℝ) := by
    apply le_trans _ (huge hk ht et hs)
    linarith only [mul_le_mul_of_nonneg_right (show 20 ≤ t^3 by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) ht 3]) tp.le]
  have short : shortBound n q D < 1/2 := by
    apply lt_of_le_of_lt _ (shortSharp hk hn ht et eh big rfl hs
      (q := q) (by nlinarith))
    exact sum_le_sum_of_subset_of_nonneg (range_mono dk)
      (fun _ _ _ => by unfold central; positivity)
  let A := Layer n k
  have cp := Nat.choose_pos (show k ≤ n by omega)
  have e := decay hk hn ht eh hp hs hq hu
  have m : (A.card:ℝ)^(r+1) * (central (D/r/2)^r)^q < 1/2 := by
    rw [show D/r = b from Nat.mul_div_cancel _ rp,pow_succ',mul_assoc,
      ← pow_mul,Nat.mul_comm r q,pow_mul,← mul_pow]
    have a : (A.card:ℝ) ≤ n.choose k := by exact_mod_cast layerBound n k
    have u1 : (A.card:ℝ)*central (b/2)^q ≤ exp (u*H) := by
      apply le_trans _ e
      rw [neg_mul,← mul_neg,exp_nat_mul]
      exact mul_le_mul a (pow_le_pow_left₀ (by unfold central; positivity) (atomExp hb) q)
        (by unfold central; positivity) (by positivity)
    apply lt_of_le_of_lt _ small_exp
    refine le_trans (mul_le_mul a (pow_le_pow_left₀ (by unfold central; positivity)
      u1 r) (by unfold central; positivity) (by positivity)) ?_
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_pow,log_exp,log_exp,eh]
    have g := mul_lt_mul_of_pos_right gap hp
    rw [neg_mul,one_div,inv_mul_eq_div] at g
    linarith [(le_div_iff₀ tp).mpr (show 1*t ≤ H by linarith)]
  have h : firstBound n q D r A.card < 1 := by unfold firstBound; linarith
  obtain ⟨M,z⟩ := first_stage A (k := k) (fun _ hx => (mem_filter.mp hx).2) rp rd h
  exact ⟨M, fun y => (z y).2.trans hL⟩
end
end QGT.Batch

namespace QGT.LB

noncomputable section
open Finset Real Filter Topology
set_option maxHeartbeats 1800000
variable {n k L q : ℕ} {s t : ℝ}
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

def bounded (A : Ask n) (X : Finset (Row n)) (q : ℕ) (h : List ℕ) (L : ℕ) :=
  ∀ y, (X.filter (fun x => run A x q h = y)).card ≤ L

theorem count (A : Ask n) (X : Finset (Row n)) (h : List ℕ) (hk : 0 < k)
    (wt : ∀ x ∈ X, x.card = k) (sep : bounded A X q h L)
    (sp : 0 < s) (ht : 0 < t) (ts : t^2 ≤ 1/100) (p : Dist n) (vp : Valid p) :
    ∑ x ∈ X, exp (score p x/(2*t*s)) ≤
      (L:ℝ) * (2*(s+1)*exp (k*(51/50*t^2)/(2*t*s)))^q := by
  let W := exp (k*(51/50*t^2)/(2*t*s))
  induction q generalizing X h p with
  | zero =>
    have small : X.card ≤ L := by simpa [run] using sep []
    rw [pow_zero,mul_one]
    apply le_trans (b := ∑ _x ∈ X, (1:ℝ))
    · exact sum_le_sum fun x hx => exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (score_le vp x (hk.trans_eq (wt x hx).symm)) (by positivity))
    simpa using (show (X.card:ℝ) ≤ L by exact_mod_cast small)
  | succ q ih =>
    let f := fun x : Row n => (A h ∩ x).card
    let a := (k:ℝ) * ∑ i ∈ A h, p i
    let T := (L:ℝ)*(2*(s+1)*W)^q
    have hm (x) (hx : x ∈ X) : f x ∈ range (k+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans_eq (wt x hx)))
    have branch (j : ℕ) :
        ∑ x ∈ X.filter (fun x => f x = j), exp (score p x/(2*t*s)) ≤
          exp (-|(j:ℝ)-a|/s) * (W*T) := by
      obtain ⟨p',vp',he⟩ := step vp (A h) j k ht ts
      let Y := X.filter (fun x => f x = j)
      have si : bounded A Y q (j::h) L := by
        intro z
        refine le_trans (card_le_card ?_) (sep (j::z))
        intro x hx
        obtain ⟨ax,ex⟩ := mem_filter.mp hx
        obtain ⟨a,u⟩ := mem_filter.mp ax
        refine mem_filter.mpr ⟨a,?_⟩
        change f x :: run A x q (f x::h) = _
        rw [u,ex]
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
    (hL : 0 < L) (sep : bounded A (layer n k) q [] L)
    (sp : 0 < s) (ht : 0 < t) (ts : t^2 ≤ 1/100) :
    log (n.choose k:ℝ) - log (n.choose k:ℝ)/(2*t*s) ≤
    log (L:ℝ) + q * (log (2*(s+1)) + k*(51/50*t^2)/(2*t*s)) := by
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
  rw [log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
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

theorem lowerExplicit {l : ℝ} (A : Ask n) (hk : 0 < k) (hn : k ≤ n)
    (hL : 0 < L) (sep : bounded A (layer n k) q [] L)
    (hl : 100 ≤ l) (el : log k = l) (lg : 20*log l ≤ l) :
    log (n.choose k:ℝ) - log (n.choose k:ℝ)/l ≤
      log (L:ℝ) + q*((l+log l+7/10)/2 + 1/100 + 51/100) := by
  have lp : 0 < l := by linarith
  have kp : (0:ℝ) < k := by positivity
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
  have b := finiteBound A hk hn hL sep sp ht ts
  rw [prod,c] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [small]) (Nat.cast_nonneg _)))

#print axioms lowerExplicit
end
end QGT.LB

namespace QGT.Lists
open LB Real Filter Topology Finset
noncomputable section
variable {n k q L : ℕ}

/-- A fiber of size at most L is exactly a legal zero-error output list. -/
def possible (fixed : Bool) (n k L q : ℕ) :=
  ∃ A : Ask n, (fixed = true → ∀ h g : List ℕ, h.length = g.length → A h = A g) ∧
    bounded A (layer n k) q [] L

def optimum (fixed : Bool) (n k L : ℕ) := sInf {q | possible fixed n k L q}

def rate (n k q : ℕ) := (q:ℝ) * log k / log (n.choose k:ℝ)

lemma lowerTest {fixed : Bool} (P : possible fixed n k L q)
    {t H c : ℝ} (hk : 0 < k) (hn : 2*k ≤ n) (hL : 0 < L)
    (ht : 100 ≤ t) (et : log (k:ℝ) = t) (eh : log (n.choose k:ℝ) = H)
    (hp : 0 < H) (hlog : 30*log t ≤ t)
    (gap : log (L:ℝ)/H + 1/t + c*((1+log t/t)/2+1/t) < 1) :
    c < rate n k q := by
  obtain ⟨A,_,sep⟩ := P
  have tt : 0 < t := by linarith
  have lg : 0 ≤ log t := log_nonneg (by linarith)
  have he := lowerExplicit A hk (by omega) hL sep ht et (by linarith)
  rw [eh] at he
  unfold rate
  rw [et,eh]
  by_contra! low
  have bound := mul_le_mul_of_nonneg_right low
    (show 0 ≤ (1+log t/t)/2+1/t by positivity)
  have eq : (q:ℝ)*t/H*((1+log t/t)/2+1/t) =
      q*((t+log t)/2+1)/H := by field_simp
  rw [eq] at bound
  have z : 1 ≤ log (L:ℝ)/H + 1/t + q*((t+log t)/2+1)/H := by
    apply le_of_mul_le_mul_right _ hp
    rw [one_mul,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',
      one_div,inv_mul_eq_div]
    linarith only [he, Nat.cast_nonneg (α := ℝ) q]
  linarith only [z,gap,bound]
end
end QGT.Lists

namespace QGT.Lists
open LB Real Filter Topology Finset
noncomputable section
variable {n k q L : ℕ}

def policy (M : Batch.Tests n q) (h : List ℕ) : Row n :=
  if e : h.length < q then M ⟨h.length,e⟩ else ∅

lemma same (M : Batch.Tests n q) (x z : Row n) (m : ℕ) (h : List ℕ)
    (e : run (policy M) x m h = run (policy M) z m h) :
    ∀ i : Fin q, h.length ≤ i.val → i.val < h.length+m →
      Batch.answers M x i = Batch.answers M z i := by
  induction m generalizing h with
  | zero => intro i a b; omega
  | succ m ih =>
    simp only [run,List.cons.injEq] at e
    obtain ⟨head,tail⟩ := e
    rw [← head] at tail
    intro i hi he
    by_cases a : h.length = i.val
    · have f : policy M h = M i := by
        unfold policy
        rw [dite_eq_left (show h.length < q by omega)]
        exact congrArg M (Fin.ext a)
      rw [f] at head
      exact head
    · exact ih _ tail i (by simp;omega) (by simp;omega)

def encode (x : Row n) : Lemma5.Point n := fun i => if i ∈ x then 1 else 0

lemma support (x : Row n) : Batch.supp (encode x) = x := by
  ext i
  by_cases h : i ∈ x <;> simp [Batch.supp,encode,h]

theorem convertFixed (fixed : Bool) (h : Batch.fits n k L q) : possible fixed n k L q := by
  obtain ⟨M,cap⟩ := h
  refine ⟨policy M,?_,?_⟩
  · intro _ h g he
    unfold policy
    simp only [he]
  intro y
  let X := (layer n k).filter fun x => run (policy M) x q [] = y
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    apply le_trans _ (cap (Batch.answers M z))
    apply card_le_card_of_injOn encode
    · intro x hx
      obtain ⟨ax,ex⟩ := mem_filter.mp hx
      have eq := same M x z q [] (ex.trans (mem_filter.mp hz).2.symm)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change (Batch.supp (encode x)).card = k
        rw [support]
        exact (mem_powersetCard.mp ax).2
      · unfold Batch.batch
        rw [support]
        exact funext fun i => eq i (by simp) (by simp)
    · intro x _ z _ e
      simpa only [support] using congrArg Batch.supp e
  · change X.card ≤ L
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

/-- An output list is a finite set of admissible supports. -/
def hasDecoder (A : Ask n) (k q L : ℕ) :=
  ∃ out : List ℕ → Finset (Row n),
    (∀ y, out y ⊆ layer n k ∧ (out y).card ≤ L) ∧
      ∀ x ∈ layer n k, x ∈ out (run A x q [])

theorem decoderIff (A : Ask n) :
    hasDecoder A k q L ↔ bounded A (layer n k) q [] L := by
  constructor
  · rintro ⟨out,legal,covers⟩ y
    refine le_trans (card_le_card ?_) (legal y).2
    intro x hx
    obtain ⟨a,e⟩ := mem_filter.mp hx
    rw [← e]
    exact covers x a
  · intro h
    exact ⟨fun y => (layer n k).filter fun x => run A x q [] = y,
      fun y => ⟨filter_subset _ _,h y⟩,fun x hx => mem_filter.mpr ⟨hx,rfl⟩⟩

#print axioms decoderIff

structure Sequence (v : ℝ) where
  n : ℕ → ℕ
  k : ℕ → ℕ
  L : ℕ → ℕ
  half : ∀ᶠ i in atTop, 2*k i ≤ n i
  grow : Tendsto k atTop atTop
  lists : Tendsto L atTop atTop
  lr : Tendsto (fun i => log (L i:ℝ)/log ((n i).choose (k i):ℝ)) atTop (𝓝 v)

variable {v : ℝ} (F : Sequence v)

def ell (i : ℕ) := log (F.k i:ℝ)
def ent (i : ℕ) := log ((F.n i).choose (F.k i):ℝ)

lemma ellTop : Tendsto (ell F) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp F.grow)

lemma little : Tendsto (fun i => log (ell F i)/ell F i) atTop (𝓝 0) := by
  simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
    (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (ellTop F)

lemma invLittle : Tendsto (fun i => 1/ell F i) atTop (𝓝 0) := by
  simp only [one_div]
  exact (ellTop F).inv_tendsto_atTop

lemma usual : ∀ᶠ i in atTop, 0 < F.k i ∧ 2*F.k i ≤ F.n i ∧ 0 < F.L i ∧
    100 ≤ ell F i ∧ 30*log (ell F i) ≤ ell F i ∧
    ell F i * ell F i ≤ ent F i ∧ 0 < ent F i := by
  filter_upwards [F.grow.eventually (eventually_ge_atTop 1),F.half,
    F.lists.eventually (eventually_ge_atTop 1),(ellTop F).eventually (eventually_ge_atTop 100),
    (little F).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/30))]
    with i hk hn hl ht hs
  let t := ell F i
  change 100 ≤ t at ht
  change log t / t < 1/30 at hs
  have tp : 0 < t := by linarith
  have cut : 30*log t ≤ t := by linarith [(div_lt_iff₀ tp).mp hs]
  have big := Batch.huge (k := F.k i) hk ht rfl cut
  have low := (Batch.popLogs hk hn (show 1 ≤ t by linarith)).1
  have bound : t*t ≤ ent F i := by
    change (F.k i:ℝ)*log 2 ≤ ent F i at low
    have u : 2 ≤ t^2 := by nlinarith
    linarith only [low,big,mul_le_mul_of_nonneg_right u (sq_nonneg t),
      mul_le_mul_of_nonneg_left Batch.logTwo (Nat.cast_nonneg (α := ℝ) (F.k i))]
  exact ⟨hk,hn,hl,ht,cut,bound,lt_of_lt_of_le (mul_pos tp tp) bound⟩

lemma below (fixed : Bool) (c : ℝ) (hc : c < 2*(1-v)) :
    ∀ᶠ i in atTop, ∀ q, possible fixed (F.n i) (F.k i) (F.L i) q →
      c < rate (F.n i) (F.k i) q := by
  have h := (F.lr.add (invLittle F)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).add (little F)).div_const 2).add
      (invLittle F) |>.const_mul c)
  filter_upwards [usual F,h.eventually (gt_mem_nhds (show v+0+c*((1+0)/2+0)<1 by linarith))]
    with i hi gap q P
  obtain ⟨hk,hn,hl,ht,hs,_,hp⟩ := hi
  exact lowerTest P hk hn hl ht rfl rfl hp hs gap

lemma chooseRank {u v : ℝ} (hv : 0 ≤ v) (hu : u < v) :
    ∃ r : ℕ, 1 ≤ r ∧ 1+(r:ℝ)*u < ((r:ℝ)+1)*v := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/(v-u))
  have pos : (0:ℝ) < r := lt_trans (by exact div_pos one_pos (by linarith)) hr
  refine ⟨r,by exact_mod_cast pos,?_⟩
  linarith [(div_lt_iff₀ (show 0 < v-u by linarith)).mp hr]

def tests (c : ℝ) (i : ℕ) := ⌈c*ent F i/ell F i⌉₊

lemma chooseBudget (c u : ℝ) (hu : 1-c/2 < u) (r : ℕ) :
    ∀ᶠ i in atTop, 2*(r:ℝ) ≤ ell F i ∧
      c * ent F i ≤ (tests F c i:ℝ) * ell F i ∧
      1-c*(1-4*(log (ell F i)/ell F i))/2 ≤ u := by
  have h := tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))
  have a := h.sub (((h.sub ((little F).const_mul 4)).const_mul c).div_const 2)
  filter_upwards [usual F,(ellTop F).eventually (eventually_ge_atTop (2*(r:ℝ))),
    a.eventually (gt_mem_nhds (show 1-c*(1-4*0)/2 < u by linarith))] with i hi hr hgap
  have tp : 0 < ell F i := by linarith [hi.2.2.2.1]
  exact ⟨hr,(div_le_iff₀ tp).mp (Nat.le_ceil _),le_of_lt hgap⟩

lemma construct (hv : 0 ≤ v) (c : ℝ) (hc : 2*(1-v) < c) :
    ∀ᶠ i in atTop, Batch.fits (F.n i) (F.k i) (F.L i) (tests F c i) := by
  by_cases hzero : v = 0
  · subst v
    obtain ⟨u,hu,un⟩ := exists_between (show 1-c/2 < 0 by linarith)
    obtain ⟨r,rp,rg⟩ := chooseRank le_rfl un
    have h := (invLittle F).neg
    filter_upwards [usual F,chooseBudget F c u hu r,
      F.lists.eventually (eventually_ge_atTop (2^(r-1))),
      h.eventually (lt_mem_nhds (show 1+(r:ℝ)*u < -(0:ℝ) by linarith))]
      with i hi hq hl gap
    obtain ⟨hk,hn,_,ht,hs,th,hp⟩ := hi
    exact Batch.zeroRate hk hn ht rfl rfl hp hs hq.1 rp (by linarith : 2 ≤ c)
      hq.2.1 hq.2.2 hl gap (by change ell F i ≤ ent F i; nlinarith)
  · obtain ⟨u,hu,uv⟩ := exists_between (show max 0 (1-c/2) < v from
      max_lt (lt_of_le_of_ne hv (Ne.symm hzero)) (by linarith))
    obtain ⟨up,cu⟩ := max_lt_iff.mp hu
    obtain ⟨r,rp,rg⟩ := chooseRank hv uv
    have h := (((invLittle F).const_add u).const_mul (r:ℝ)).const_add (1:ℝ)
    have g := h.eventually_lt (F.lr.const_mul ((r:ℝ)+1)) (by simpa using rg)
    filter_upwards [usual F,chooseBudget F c u cu r,g,
      (invLittle F).eventually (gt_mem_nhds (show 0 < u/2 by linarith))]
      with i hi hq gap pu
    obtain ⟨hk,hn,hl,ht,hs,th,hp⟩ := hi
    exact Batch.positive hk hn ht rfl rfl hp hs th hq.1 rp hq.2.1 hq.2.2
      (by change 1/ell F i < u/2 at pu; rw [show 2/ell F i = 2*(1/ell F i) by ring]; linarith) hl gap

lemma upper (fixed : Bool) (hv : 0 ≤ v) (hv' : v ≤ 1) (d : ℝ) (hd : 2*(1-v) < d) :
    ∀ᶠ i in atTop, ∃ q, possible fixed (F.n i) (F.k i) (F.L i) q ∧
      rate (F.n i) (F.k i) q < d := by
  obtain ⟨c,hc,cd⟩ := exists_between hd
  have cp : 0 < c := by linarith
  filter_upwards [usual F,construct F hv c hc,
    (invLittle F).eventually (gt_mem_nhds (show 0 < d-c by linarith))]
    with i hi M low
  refine ⟨_,convertFixed fixed M,?_⟩
  obtain ⟨_,_,_,ht,_,th,hp⟩ := hi
  let t := ell F i
  let H := ent F i
  change 100 ≤ t at ht
  change 0 < H at hp
  change t*t ≤ H at th
  change 1/t < d-c at low
  have tp : 0 < t := by linarith
  have e := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (show 0 ≤ c*H/t by positivity)) tp
  rw [add_mul,div_mul_cancel₀ _ tp.ne',one_mul] at e
  change (↑⌈c*H/t⌉₊:ℝ)*t/H < d
  have s : t/H ≤ 1/t := (div_le_div_iff₀ hp tp).mpr (by linarith)
  exact lt_of_le_of_lt (show (↑⌈c*H/t⌉₊:ℝ)*t/H ≤ c + t/H by
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']; exact e.le) (by linarith)

theorem attained (fixed : Bool) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ∀ᶠ i in atTop, possible fixed (F.n i) (F.k i) (F.L i)
      (optimum fixed (F.n i) (F.k i) (F.L i)) := by
  filter_upwards [upper F fixed hv hv' 3 (by linarith)] with i hi
  obtain ⟨q,p,_⟩ := hi
  exact Nat.sInf_mem (s := {m | possible fixed (F.n i) (F.k i) (F.L i) m}) ⟨q,p⟩

#print axioms attained

/-- Proposition 1. Set fixed to true for a single nonadaptive batch,
    or false for an unrestricted adaptive policy. -/
theorem growingLists (fixed : Bool) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Tendsto (fun i => rate (F.n i) (F.k i) (optimum fixed (F.n i) (F.k i) (F.L i)))
      atTop (𝓝 (2*(1-v))) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [below F fixed c hc,upper F fixed hv hv' 3 (by linarith)] with i lo hi
    obtain ⟨q,p,_⟩ := hi
    exact lo _ (Nat.sInf_mem (s := {q | possible fixed (F.n i) (F.k i) (F.L i) q}) ⟨q,p⟩)
  · intro d hd
    filter_upwards [upper F fixed hv hv' d hd,usual F] with i hi reg
    obtain ⟨q,p,lt⟩ := hi
    have le : optimum fixed (F.n i) (F.k i) (F.L i) ≤ q :=
      Nat.sInf_le (s := {j | possible fixed (F.n i) (F.k i) (F.L i) j}) p
    refine lt_of_le_of_lt ?_ lt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
      (show 0 ≤ ell F i by linarith [reg.2.2.2.1])) reg.2.2.2.2.2.2.le

#print axioms convertFixed
#print axioms construct
#print axioms growingLists
end
end QGT.Lists
