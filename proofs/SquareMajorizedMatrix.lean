import GreenTruncation

open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace SquareMajorizedMatrix
open GreenTruncation GreenTraceShift
set_option maxHeartbeats 1000000

abbrev Seq := lp (fun _ : ℕ => ℝ) 2

theorem mem_square {f : ℕ→ℝ} (h : Summable (fun j => (f j)^2)) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).2
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem norm_sq (x : Seq) : ‖x‖^2=∑' i, (x i)^2 := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x).tsum_eq
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H.symm

variable (A : ℕ→ℕ→ℝ) (d : ℕ→ℝ) (C : ℝ)
variable (hd : ∀ j, 0≤d j) (hs : Summable d) (hC : 0≤C)
variable (hA : ∀ j l, (A j l)^2≤C*d j*d l)
include hs hA

theorem row_summable (j : ℕ) : Summable (fun l => (A j l)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hA j) (hs.mul_left (C*d j))

noncomputable def row (j : ℕ) : Seq := ⟨A j,mem_square (row_summable A d C hs hA j)⟩

theorem row_norm_sq (j : ℕ) : ‖row A d C hs hA j‖^2≤C*d j*(∑' l,d l) := by
  rw [norm_sq,← tsum_mul_left]
  exact (row_summable A d C hs hA j).tsum_le_tsum (hA j) (hs.mul_left _)

theorem inner_square_bound (x : Seq) (j : ℕ) :
    (⟪row A d C hs hA j,x⟫_ℝ)^2≤(C*(∑' l,d l)*‖x‖^2)*d j := by
  have H := abs_real_inner_le_norm (row A d C hs hA j) x
  have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs,mul_pow] at H'
  calc
    _ ≤ ‖row A d C hs hA j‖^2*‖x‖^2 := H'
    _ ≤ C*d j*(∑' l,d l)*‖x‖^2 := mul_le_mul_of_nonneg_right (row_norm_sq A d C hs hA j) (sq_nonneg _)
    _ = _ := by ring

noncomputable def act (x : Seq) : Seq :=
  ⟨fun j => ⟪row A d C hs hA j,x⟫_ℝ,mem_square
    (Summable.of_nonneg_of_le (fun j => sq_nonneg _) (inner_square_bound A d C hs hA x) (hs.mul_left _))⟩

include hd hC
theorem act_norm (x : Seq) : ‖act A d C hs hA x‖≤Real.sqrt C*(∑' l,d l)*‖x‖ := by
  have hsum : 0≤∑' l,d l := tsum_nonneg hd
  have H : ‖act A d C hs hA x‖^2≤C*(∑' l,d l)^2*‖x‖^2 := by
    rw [norm_sq]
    calc
      _ ≤ ∑' j, (C*(∑' l,d l)*‖x‖^2)*d j := by
        apply (Summable.of_nonneg_of_le (fun j => sq_nonneg _) (inner_square_bound A d C hs hA x) (hs.mul_left _)).tsum_le_tsum
        · exact inner_square_bound A d C hs hA x
        · exact hs.mul_left _
      _ = _ := by rw [tsum_mul_left]; ring
  have HE : (Real.sqrt C*(∑' l,d l)*‖x‖)^2=C*(∑' l,d l)^2*‖x‖^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hC]
  have hR : 0≤Real.sqrt C*(∑' l,d l)*‖x‖ := by positivity
  nlinarith [norm_nonneg (act A d C hs hA x)]

noncomputable def matrixOp : Seq→L[ℝ] Seq :=
  ({toFun := act A d C hs hA
    map_add' := by
      intro x y
      apply lp.ext
      funext j
      change ⟪row A d C hs hA j,x+y⟫_ℝ=⟪row A d C hs hA j,x⟫_ℝ+⟪row A d C hs hA j,y⟫_ℝ
      exact inner_add_right _ _ _
    map_smul' := by
      intro c x
      apply lp.ext
      funext j
      change ⟪row A d C hs hA j,c • x⟫_ℝ=c*⟪row A d C hs hA j,x⟫_ℝ
      exact real_inner_smul_right _ _ _} : Seq→ₗ[ℝ] Seq).mkContinuous
    (Real.sqrt C*(∑' l,d l)) (act_norm A d C hd hs hC hA)

theorem matrixOp_bound : ‖matrixOp A d C hd hs hC hA‖≤Real.sqrt C*(∑' l,d l) :=
  ContinuousLinearMap.opNorm_le_bound _ (by have H : 0≤∑' l,d l := tsum_nonneg hd; positivity)
    (act_norm A d C hd hs hC hA)

theorem matrixOp_entry (j l : ℕ) : matrixOp A d C hd hs hC hA (lp.single 2 l (1:ℝ)) j=A j l := by
  change ⟪row A d C hs hA j,lp.single 2 l (1:ℝ)⟫_ℝ=_
  rw [lp.inner_single_right]
  simp [row]

#print axioms matrixOp_bound
#print axioms matrixOp_entry
end SquareMajorizedMatrix
