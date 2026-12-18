import Std

/-! Finite implications used by the diameter and allocation arguments.
    Symbols can be nonbinary. The probability estimates are separate. -/
namespace QGT.AddressAllocation

variable {I A : Type} [DecidableEq A]

def dist (idx : List I) (x y : I → A) : Nat :=
  (idx.filter (fun i => !decide (x i = y i))).length

theorem triangle (idx : List I) (x y z : I → A) :
    dist idx x y ≤ dist idx x z + dist idx y z := by
  induction idx with
  | nil => simp [dist]
  | cons i tail ih =>
    unfold dist at *
    simp only [List.filter_cons]
    split <;> split <;> split <;> simp_all <;> omega

/-- Eliminating far candidates relative to the truth contracts the diameter. -/
theorem survivors (idx : List I) (truth : I → A) (keep : (I → A) → Prop)
    (d : Nat) (close : ∀ z, keep z → 4 * dist idx z truth ≤ d)
    (x y : I → A) (hx : keep x) (hy : keep y) :
    2 * dist idx x y ≤ d := by
  have a := close x hx
  have b := close y hy
  have c := triangle idx x y truth
  omega

def total (idx : List I) (f : I → Bool) : Nat :=
  (idx.filter f).length

/-- Different inclusion decisions require different feature values. -/
theorem poolBound (idx : List I) (x y : I → A) (test : I → A → Bool) :
    total idx (fun i => test i (x i)) ≤
    total idx (fun i => test i (y i)) + dist idx x y := by
  induction idx with
  | nil => simp [total, dist]
  | cons i tail ih =>
    unfold total dist at *
    by_cases h : x i = y i
    · cases e : test i (y i) <;> simp [h, e] <;> omega
    · cases a : test i (x i) <;> cases b : test i (y i) <;>
        simp [h, a, b] <;> omega

/-- Rounding down the number of coordinates per target loses at most half. -/
theorem allocation (t a : Nat) (positive : 0 < a) (fits : a ≤ t) :
    a * (t / a) ≤ t ∧ t ≤ 2 * (a * (t / a)) := by
  have eq := Nat.mod_add_div t a
  have rem := Nat.mod_lt t positive
  have one : 1 ≤ t / a := (Nat.le_div_iff_mul_le positive).mpr (by simpa)
  have lo := Nat.mul_le_mul_left a one
  rw [Nat.mul_one] at lo
  omega

/-- M signs with signed agreement at most M/2 differ in at least M/4 positions. -/
theorem disagreements (agree differ : Nat)
    (h : 2 * agree ≤ agree + differ + 2 * differ) :
    agree + differ ≤ 4 * differ := by omega

end QGT.AddressAllocation

#print axioms QGT.AddressAllocation.triangle
#print axioms QGT.AddressAllocation.survivors
#print axioms QGT.AddressAllocation.poolBound
#print axioms QGT.AddressAllocation.allocation
#print axioms QGT.AddressAllocation.disagreements
