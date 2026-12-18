import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Real inequalities in the two-sample argument. Joint entropies are
    scalar inputs. In particular the two Shannon inequalities below are
    hypotheses, not a formal development of probability theory. -/
namespace QGT.TwoSamples

/-- Compare the two quotient errors after the input errors are scaled. -/
theorem coarseError (u v i j : ℝ)
    (hi : i ≤ u) (hu : u < i + 1) (hj : j ≤ v) (hv : v < j + 1) :
    (i - j)^2 ≤ 2 * (u - v)^2 + 2 := by
  have h₁ : 0 ≤ 1 - ((i - j) - (u - v)) := by linarith
  have h₂ : 0 ≤ 1 + ((i - j) - (u - v)) := by linarith
  nlinarith only [mul_nonneg h₁ h₂, sq_nonneg ((i - j) - 2 * (u - v))]

/-- The two hypotheses express nonnegative I(A;B|Z) and H(Z|A,B).
    The conclusion bounds H(Z) via I(A;B), H(Z|A) and H(Z|B). -/
theorem commonBound (a b z ab az bz abz : ℝ)
    (submod : z + abz ≤ az + bz) (mono : ab ≤ abz) :
    z ≤ a + b - ab + (az - a) + (bz - b) := by
  linarith

/-- Scaled version of the site sampling bound. m and r are the sizes
    of a sample and its complement. h is entropy per site, e is the
    entropy after the earlier transcript. -/
theorem siteBound (m r h e a b c : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r)
    (ha : a ≤ m * h) (hb : b ≤ m * h) (hc : m * (e - b) ≤ r * c) :
    r * (a - c) ≤ m * ((m + r) * h - e) := by
  linarith only [mul_le_mul_of_nonneg_left ha hr, mul_le_mul_of_nonneg_left hb hm, hc]

/-- If the lists are independent before observing their sum record,
    the conditional mutual information is a four-term difference.
    s, sa, sb and sab are the entropies of the remaining sums. -/
theorem recordIdentity (a b ab y ay by' aby s sa sb sab : ℝ)
    (indep : ab = a + b) (hs : y = s)
    (ha : ay - a = sa) (hb : by' - b = sb) (hab : aby - ab = sab) :
    ay + by' - y - aby = sa + sb - s - sab := by
  linarith

/-- Diminishing increments imply a decreasing gain over any window. -/
theorem gain (f : ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ j → f (j+1) - f j ≤ f (i+1) - f i)
    (x y w : ℕ) (hxy : x ≤ y) :
    f (y+w) - f y ≤ f (x+w) - f x := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← Nat.add_assoc y w 1, ← Nat.add_assoc x w 1]
    linarith only [ih, h (x+w) (y+w) (Nat.add_le_add_right hxy w)]

/-- A local record with d remaining draws and two list sizes a,b. -/
theorem recordNonneg (f : ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ j → f (j+1) - f j ≤ f (i+1) - f i)
    (d a b : ℕ) :
    0 ≤ f (d+a) + f (d+b) - f (d+a+b) - f d := by
  linarith only [gain f h d (d+a) b (Nat.le_add_right d a)]

/-- The slope change needed for a large second difference.
    lo and hi bound the two secant slopes from above and below. -/
theorem slopeLoss (p left mid right lo hi cost : ℝ)
    (h₁ : mid - left ≤ p * lo) (h₂ : p * hi ≤ right - mid)
    (h₃ : cost ≤ 2 * mid - right - left) :
    cost ≤ p * (lo - hi) := by
  linarith

#print axioms coarseError
#print axioms commonBound
#print axioms siteBound
#print axioms recordIdentity
#print axioms gain
#print axioms recordNonneg
#print axioms slopeLoss

end QGT.TwoSamples
