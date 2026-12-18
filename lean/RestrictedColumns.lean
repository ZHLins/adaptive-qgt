import Std

namespace QGT.RestrictedColumns

/-- On a binary vector space, a nonzero coordinate g becomes zero on
    ker f exactly when it agrees with f. Only closure under addition
    and the two coordinate laws are used. -/
theorem vanishesOnRestriction {V : Type} (add : V → V → V)
    (f g : V → Bool)
    (hf : ∀ x y, f (add x y) = (f x ^^ f y))
    (hg : ∀ x y, g (add x y) = (g x ^^ g y))
    (nonzero : ∃ x, g x = true) :
    (∀ x, f x = false → g x = false) ↔ f = g := by
  constructor
  · intro vanishes
    obtain ⟨a, ha⟩ := nonzero
    have hfa : f a = true := by
      cases h : f a with
      | true => rfl
      | false => exact Bool.noConfusion (ha.symm.trans (vanishes a h))
    funext x
    cases hx : f x with
    | false => exact (vanishes x hx).symm
    | true =>
      have hzero : f (add x a) = false := by rw [hf, hx, hfa]; rfl
      have he := vanishes (add x a) hzero
      rw [hg, ha] at he
      cases h : g x <;> simp [h] at he ⊢
  · intro h x hx
    exact h ▸ hx

/-- Each primary site contributes +1 to the doubled centered contrast
    when the two rival words are complementary and the mask is the first word. -/
theorem centeredBit (x y : Int) (hx : x = 0 ∨ x = 1) (hpair : x+y = 1) :
    (2*x-1)*(x-y) = 1 := by
  rcases hx with h | h <;> subst x <;> simp <;> omega

def doubledContrast : List (Int × Int) → Int
  | [] => 0
  | (x,y) :: tail => (2*x-1)*(x-y) + doubledContrast tail

theorem centeredWord (pairs : List (Int × Int))
    (h : ∀ v ∈ pairs, (v.1 = 0 ∨ v.1 = 1) ∧ v.1 + v.2 = 1) :
    doubledContrast pairs = (pairs.length : Int) := by
  induction pairs with
  | nil => rfl
  | cons v tail ih =>
    obtain ⟨x,y⟩ := v
    have hv := h (x,y) (by simp)
    have hs := ih (by
      intro a ha
      exact h a (by simp [ha]))
    rw [doubledContrast, centeredBit x y hv.1 hv.2, hs, List.length_cons]
    omega

/-- A signed shift is the difference of its positive and negative
    unary layers. The cutoff J bounds the absolute value. -/
def layers (v : Int) : Nat → Int
  | 0 => 0
  | j+1 => layers v j + (if v ≥ (j : Int) + 1 then 1 else 0) -
                        (if -v ≥ (j : Int) + 1 then 1 else 0)

theorem layerSum (v : Int) (J : Nat) :
    layers v J = min (J : Int) (max (-(J : Int)) v) := by
  induction J with
  | zero => rw [layers]; omega
  | succ j ih =>
    rw [layers, ih]
    split <;> split <;> omega

theorem signedShift (v : Int) (J : Nat) (lo : -(J : Int) ≤ v)
    (hi : v ≤ (J : Int)) : layers v J = v := by
  rw [layerSum]
  omega

/-- The entries record the true bit, the desired pool and the flip mask. -/
structure Site where
  bit : Bool
  pool : Bool
  flip : Bool

def countSites (accept : Site → Bool) (xs : List Site) : Int :=
  (xs.map (fun s => if accept s then (1 : Int) else 0)).sum

/-- Every flipped count can be obtained by querying the symmetric
    difference and reusing one measurement on the flip mask. -/
theorem flipCount (xs : List Site) :
    countSites (fun s => (s.bit ^^ s.flip) && s.pool) xs =
      countSites (fun s => s.bit && (s.pool ^^ s.flip)) xs -
      countSites (fun s => s.bit && s.flip) xs +
      countSites (fun s => s.pool && s.flip) xs := by
  unfold countSites
  induction xs with
  | nil => simp
  | cons s xs ih =>
    obtain ⟨x,u,f⟩ := s
    cases x <;> cases u <;> cases f <;>
      simp at ih ⊢ <;> omega

/-- Denominator-cleared binary regression formula. For the two
    branches the masses are a,b and the response totals are x,y.
    The left side is the square of the covariance numerator.
    The right side uses the variance numerator of the sign and
    the between-branch sum of squares, with common factors cleared. -/
theorem binaryRegression (a b x y : Int) :
    a*b*((a+b)*(x-y)-(a-b)*(x+y))^2 =
      ((a+b)^2-(a-b)^2)*((a+b)*(b*x^2+a*y^2)-a*b*(x+y)^2) := by
  grind

/-- One coordinate contributes the retention probability times
    the difference of the two conditional means to the expected drop.
    Here a and b are unnormalized mask masses and x,y the means. -/
theorem maskCovariance (a b x y : Int) :
    (a+b)*(a*x) - (a*x+b*y)*a = a*b*(x-y) := by
  grind

end QGT.RestrictedColumns

#print axioms QGT.RestrictedColumns.vanishesOnRestriction
#print axioms QGT.RestrictedColumns.centeredBit
#print axioms QGT.RestrictedColumns.centeredWord
#print axioms QGT.RestrictedColumns.layerSum
#print axioms QGT.RestrictedColumns.signedShift
#print axioms QGT.RestrictedColumns.flipCount
#print axioms QGT.RestrictedColumns.binaryRegression
#print axioms QGT.RestrictedColumns.maskCovariance
