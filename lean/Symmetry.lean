import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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

#print axioms det_iff
#print axioms derandomize

theorem arbitraryUpper {L q d : ℕ} {f : Bool} {p : ℝ} (h : Best n k q L d f p)
    (hk : k ≤ n) (A : Ω → Plan n)
    (ha : ∀ ω, legal k L f (A ω))
    (hm : ∀ x ∈ layer n k, MeasurableSet {ω | hits q d (A ω) x}) :
    avg (layer n k) (fun x => μ.real {ω | hits q d (A ω) x}) ≤ p ∧
      ∃ x ∈ layer n k, μ.real {ω | hits q d (A ω) x} ≤ p := by
  obtain ⟨B,hb,hB⟩ := derandomize μ A ha hm
  have up := hB.trans (h.2 B hb)
  have he : (layer n k).Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  have cp : (0:ℝ) < (layer n k).card := by exact_mod_cast card_pos.mpr he
  refine ⟨up,exists_le_of_sum_le (g := fun _ => p) he ?_⟩
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact (div_le_iff₀ cp).mp up

#print axioms bestExists
#print axioms arbitraryUpper

end
end QGT.Sym
