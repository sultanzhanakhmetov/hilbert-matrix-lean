import CenteredGreenWeightedColumn
import SquareMajorizedMatrix

open Filter Set Finset
open scoped Topology
namespace CenteredGreenErrorOperator
open CenteredGreenTail CenteredGreenKernel CenteredGreenRowBound CenteredGreenErrorRow CenteredGreenWeighted CenteredGreenWeightedRow
set_option maxHeartbeats 1000000

theorem square_ratio_majorant {x y q : ℝ} (hx : 0<x) (hy : 0<y) (hq : 0≤q)
    (H : q≤max x y/min x y) :
    (q*(1/(max x y)^3))^2≤(1/x^3)*(1/y^3) := by
  have Hp : 0≤1/(max x y)^3 := by positivity
  refine (pow_le_pow_left₀ (mul_nonneg hq Hp) (mul_le_mul_of_nonneg_right H Hp) 2).trans ?_
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    have E : (y/x*(1/y^3))^2=1/(x^2*y^4) := by field_simp <;> ring
    rw [E,div_mul_div_comm,one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    have H1 : x*y^3≤y^4 := by nlinarith [mul_le_mul_of_nonneg_right h (show 0≤y^3 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left H1 (sq_nonneg x)]
  · rw [max_eq_left h,min_eq_right h]
    have E : (x/y*(1/x^3))^2=1/(y^2*x^4) := by field_simp <;> ring
    rw [E,div_mul_div_comm,one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    have H1 : y*x^3≤x^4 := by nlinarith [mul_le_mul_of_nonneg_right h (show 0≤x^3 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left H1 (sq_nonneg y)]

theorem one_le_ratio {x y : ℝ} (hx : 0<x) (hy : 0<y) : 1≤max x y/min x y := by
  apply (le_div_iff₀ (lt_min hx hy)).2
  simpa using (min_le_left x y).trans (le_max_left x y)

theorem centered_error_ops (α : ℝ) (ha : 1/2≤α) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let b := X α n
      let w := fun j : ℕ => weight (b-1/2) (X α (n+j))
      ∃ (A B : SquareMajorizedMatrix.Seq→L[ℝ] SquareMajorizedMatrix.Seq),
      ‖A‖≤64*|δ α|/b^2 ∧ ‖B‖≤64*|δ α|/b^2 ∧
      (∀ j l : ℕ, A (lp.single 2 l (1:ℝ)) j=error α ha (n+j) (n+l)) ∧
      (∀ j l : ℕ, B (lp.single 2 l (1:ℝ)) j=(w j/w l)*error α ha (n+j) (n+l)) := by
  have H := (centered_G_eventually α ha).and ((X_atTop α).eventually_ge_atTop 1)
  obtain ⟨n₀,Hn⟩ := eventually_atTop.mp H
  refine ⟨n₀,?_⟩
  intro n hn
  let b := X α n
  let N := b-1/2
  let w := fun j : ℕ => weight N (X α (n+j))
  let a := fun j l : ℕ => error α ha (n+j) (n+l)
  let e := fun j l : ℕ => (w j/w l)*a j l
  let d := fun j : ℕ => 1/(b+j)^3
  let C := (16*|δ α|)^2
  have hb : 1≤b := (Hn n hn).2
  have hN : 0<N := by dsimp [N]; linarith
  have hNb : N≤b := by dsimp [N]; linarith
  have hxb (j : ℕ) : b≤X α (n+j) := X_mono α (Nat.le_add_right n j)
  have hx (j : ℕ) : 0<X α (n+j) := by linarith [hxb j]
  have hw (j : ℕ) : 0<w j := weight_pos hN (hNb.trans (hxb j))
  have HE (j l : ℕ) : |a j l|≤16*|δ α| *(1/(max (X α (n+j)) (X α (n+l)))^3) := by
    dsimp [a]
    rw [error_eq,← X_max,← div_eq_mul_one_div]
    exact (Hn _ (hn.trans ((Nat.le_add_right n j).trans (le_max_left (n+j) (n+l))))).1
  have Hq (j l : ℕ) (q : ℝ) (hq : 0≤q)
      (Hq : q≤max (X α (n+j)) (X α (n+l))/min (X α (n+j)) (X α (n+l))) :
      (q*a j l)^2≤C*d j*d l := by
    have H1 := mul_le_mul_of_nonneg_left (HE j l) hq
    have H2 := pow_le_pow_left₀ (mul_nonneg hq (abs_nonneg _)) H1 2
    rw [mul_pow,sq_abs] at H2
    have H3 := square_ratio_majorant (hx j) (hx l) hq Hq
    have H4 := mul_le_mul_of_nonneg_left H3 (sq_nonneg (16*|δ α|))
    rw [X_add,X_add] at H4
    calc
      _ ≤ (q*(16*|δ α| *(1/(max (X α (n+j)) (X α (n+l)))^3)))^2 := by
        rw [mul_pow]; exact H2
      _ = C*(q*(1/(max (X α (n+j)) (X α (n+l)))^3))^2 := by dsimp [C]; ring
      _ ≤ C*d j*d l := by
        rw [X_add,X_add]
        dsimp [C,d,b] at H4 ⊢
        linarith only [H4]
  have Ha (j l : ℕ) : (a j l)^2≤C*d j*d l := by
    simpa only [one_mul] using Hq j l 1 (by norm_num) (one_le_ratio (hx j) (hx l))
  have He (j l : ℕ) : (e j l)^2≤C*d j*d l :=
    Hq j l _ (div_nonneg (hw j).le (hw l).le) (weight_ratio_le hN (hNb.trans (hxb j)) (hNb.trans (hxb l)))
  have Hd : ∀ j, 0≤d j := by intro j; dsimp [d]; positivity
  have HS := inv_cube_sum_bound b hb
  have HC : 0≤C := sq_nonneg _
  let A := SquareMajorizedMatrix.matrixOp a d C Hd HS.1 HC Ha
  let B := SquareMajorizedMatrix.matrixOp e d C Hd HS.1 HC He
  have HH : Real.sqrt C*(∑' l,d l)≤64*|δ α|/b^2 := by
    calc
      _ = 16*|δ α| *(∑' l,d l) := by dsimp [C]; rw [Real.sqrt_sq (by positivity)]
      _ ≤ 16*|δ α| *(4/b^2) := mul_le_mul_of_nonneg_left HS.2 (by positivity)
      _ = _ := by ring
  exact ⟨A,B,(SquareMajorizedMatrix.matrixOp_bound a d C Hd HS.1 HC Ha).trans HH,
    (SquareMajorizedMatrix.matrixOp_bound e d C Hd HS.1 HC He).trans HH,
    SquareMajorizedMatrix.matrixOp_entry a d C Hd HS.1 HC Ha,
    SquareMajorizedMatrix.matrixOp_entry e d C Hd HS.1 HC He⟩

#print axioms square_ratio_majorant
#print axioms centered_error_ops
end CenteredGreenErrorOperator
