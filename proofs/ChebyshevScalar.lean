import ChebyshevDifference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Set Filter
namespace ChebyshevScalar
open ChebyshevDifference

theorem T_cos (θ : ℝ) (n : ℕ) : T (Real.cos θ) n=Real.cos ((n:ℝ)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n ih₀ ih₁ =>
    rw [T,ih₀,ih₁]
    push_cast
    have E : Real.cos (((n:ℝ)+1+1)*θ) =
        2*Real.cos θ*Real.cos (((n:ℝ)+1)*θ)-Real.cos ((n:ℝ)*θ) := by
      rw [show ((n:ℝ)+1+1)*θ=((n:ℝ)+1)*θ+θ by ring,Real.cos_add,
        show (n:ℝ)*θ=((n:ℝ)+1)*θ-θ by ring,Real.cos_sub]
      ring
    convert E.symm using 1 <;> ring

theorem U_cos_sin (θ : ℝ) (n : ℕ) :
    U (Real.cos θ) n*Real.sin θ=Real.sin (((n:ℝ)+1)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    simp only [U,Nat.cast_one]
    rw [show ((1:ℝ)+1)*θ=θ+θ by ring,Real.sin_add]
    ring
  | more n ih₀ ih₁ =>
    rw [U]
    have E : (2*Real.cos θ*U (Real.cos θ) (n+1)-U (Real.cos θ) n)*Real.sin θ =
        2*Real.cos θ*(U (Real.cos θ) (n+1)*Real.sin θ)-U (Real.cos θ) n*Real.sin θ := by ring
    rw [E,ih₀,ih₁]
    push_cast
    rw [show ((n:ℝ)+2+1)*θ=((n:ℝ)+1+1)*θ+θ by ring,Real.sin_add,
      show ((n:ℝ)+1)*θ=((n:ℝ)+1+1)*θ-θ by ring,Real.sin_sub]
    ring

theorem abs_sin_nat_mul_le (θ : ℝ) (n : ℕ) : |Real.sin ((n:ℝ)*θ)|≤(n:ℝ)*|Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,one_mul,Real.sin_add]
    calc
      _ ≤ |Real.sin ((n:ℝ)*θ)*Real.cos θ|+|Real.cos ((n:ℝ)*θ)*Real.sin θ| := abs_add_le _ _
      _ ≤ (n:ℝ)*|Real.sin θ|+|Real.sin θ| := by
        rw [abs_mul,abs_mul]
        apply add_le_add
        · exact ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans_eq (mul_one _)).trans ih
        · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      _ = _ := by ring

theorem T_bound (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) : |T x n|≤1 := by
  rw [← Real.cos_arccos hx.1 hx.2,T_cos]
  exact Real.abs_cos_le_one _

theorem U_interior_bound (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) (n : ℕ) : |U x n|≤(n:ℝ)+1 := by
  let θ := Real.arccos x
  have Hcos : Real.cos θ=x := Real.cos_arccos hx.1.le hx.2.le
  have Hsin : 0<Real.sin θ := by
    unfold θ
    rw [Real.sin_arccos]
    apply Real.sqrt_pos.2
    nlinarith [mul_pos (show 0<1-x by linarith [hx.2]) (show 0<1+x by linarith [hx.1])]
  have H := abs_sin_nat_mul_le θ (n+1)
  push_cast at H
  rw [← U_cos_sin θ n,abs_mul,abs_of_pos Hsin,Hcos] at H
  push_cast at H
  exact le_of_mul_le_mul_right H Hsin

theorem U_continuous (n : ℕ) : Continuous (fun x : ℝ => U x n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]; exact continuous_const
  | one => simp [U]; fun_prop
  | more n ih₀ ih₁ =>
    simp only [U]
    exact ((continuous_const.mul continuous_id).mul ih₁).sub ih₀

theorem U_bound (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) : |U x n|≤(n:ℝ)+1 := by
  have HC : IsClosed {y : ℝ | |U y n|≤(n:ℝ)+1} :=
    isClosed_le (U_continuous n).abs continuous_const
  have H : Ioo (-1:ℝ) 1 ⊆ {y : ℝ | |U y n|≤(n:ℝ)+1} :=
    fun y hy => U_interior_bound y hy n
  have H' := closure_minimal H HC
  rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)] at H'
  exact H' hx

#print axioms T_bound
#print axioms U_bound
end ChebyshevScalar
