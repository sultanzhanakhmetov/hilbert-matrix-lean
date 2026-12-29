import Lean

/-!
A standalone Lean 4 formalization of the exact finite Dirichlet Green-kernel
identity in equations (2.3)–(2.4), over the rational numbers and for arbitrary
nonzero edge weights (hence including rational shifts of the paper).
No assertion about the infinite operator or asymptotic estimate is made.
-/

namespace HilbertOscillations

def tailFrom (w : Nat → Rat) (j : Nat) : Nat → Rat
  | 0 => 0
  | m+1 => w j + tailFrom w (j+1) m

def green (d : Nat → Rat) (n l j : Nat) : Rat :=
  tailFrom (fun k => if l ≤ k then (d k)⁻¹ else 0) j (n-j)

theorem green_boundary (d : Nat → Rat) (n l : Nat) : green d n l n = 0 := by
  simp [green, tailFrom]

private theorem sub_add_right (a b : Rat) : (a+b)-b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

theorem green_difference (d : Nat → Rat) (n l j : Nat) (hj : j < n) :
    green d n l j - green d n l (j+1) =
      if l ≤ j then (d j)⁻¹ else 0 := by
  unfold green
  have h : n-j = (n-(j+1))+1 := by omega
  rw [h, tailFrom, sub_add_right]

theorem green_flux (d : Nat → Rat) (n l j : Nat)
    (hj : j < n) (hd : d j ≠ 0) :
    d j * (green d n l j - green d n l (j+1)) =
      if l ≤ j then 1 else 0 := by
  rw [green_difference d n l j hj]
  split
  · exact Rat.mul_inv_cancel _ hd
  · exact Rat.mul_zero _

/-- The matrix action at j is outgoing minus incoming flux, with no
incoming flux at j=0. This is precisely (2.3), with Dirichlet value u_n=0. -/
def divergence (d : Nat → Rat) (u : Nat → Rat) (j : Nat) : Rat :=
  d j * (u j - u (j+1)) -
    match j with
    | 0 => 0
    | k+1 => d k * (u k - u (k+1))

private theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

private theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  have hz : -(0 : Rat) = 0 := by
    have h := Rat.neg_add_cancel (0 : Rat)
    rwa [Rat.add_zero] at h
  rw [Rat.sub_eq_add_neg, hz, Rat.add_zero]

private theorem step_indicator (l j : Nat) :
    (if l ≤ j+1 then (1 : Rat) else 0) -
      (if l ≤ j then 1 else 0) = if l = j+1 then 1 else 0 := by
  by_cases h : l ≤ j
  · have h' : l ≤ j+1 := by omega
    have hn : l ≠ j+1 := by omega
    simp [h, h', hn, rat_sub_self]
  · by_cases h' : l ≤ j+1
    · have he : l = j+1 := by omega
      have hn : ¬ j+1 ≤ j := by omega
      simp [he, hn, rat_sub_zero]
    · have hn : l ≠ j+1 := by omega
      simp [h, h', hn, rat_sub_self]

/-- Every finite Green column solves the exact discrete divergence equation.
This is an all-size, all-nonzero-rational-weights theorem, not a finite test. -/
theorem green_is_right_inverse (d : Nat → Rat) (n l j : Nat)
    (hj : j < n) (hd : ∀ k, k < n → d k ≠ 0) :
    divergence d (green d n l) j = if l = j then 1 else 0 := by
  cases j with
  | zero =>
    change d 0 * (green d n l 0 - green d n l 1) - 0 = _
    rw [green_flux d n l 0 hj (hd 0 hj)]
    by_cases he : l = 0
    · subst l
      simp [rat_sub_zero]
    · have hle : ¬ l ≤ 0 := by omega
      simp [he, hle, rat_sub_self]
  | succ j =>
    change d (j+1) * (green d n l (j+1) - green d n l (j+1+1)) -
      d j * (green d n l j - green d n l (j+1)) = _
    rw [green_flux d n l (j+1) hj (hd (j+1) hj)]
    have hj' : j < n := by omega
    rw [green_flux d n l j hj' (hd j hj')]
    exact step_indicator l j

#print axioms green_boundary
#print axioms green_difference
#print axioms green_flux
#print axioms green_is_right_inverse

end HilbertOscillations
