import GreenSpectralExp
import LogEmbeddingPowerInverse

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingExpStrong
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingFunctional LogEmbeddingPowerInverse
open GreenTraceShift GreenSmoothFunctional OperatorExpGeneric GreenSpectralExp
set_option maxHeartbeats 1000000

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

theorem lift_exp_hasSum (A : Seq→L[ℝ] Seq) (n : ℕ) (f : H) :
    HasSum (fun m : ℕ => ((m.factorial:ℝ)⁻¹) • (lift n (A^m)) f) (lift n (NormedSpace.exp ℝ A) f) := by
  have HH := (E n).hasSum (exp_apply_hasSum A ((E n).adjoint f))
  simpa only [lift,ContinuousLinearMap.comp_apply,map_smul] using HH

theorem lift_exp_strong (A : Seq→L[ℝ] Seq) (B : H→L[ℝ] H)
    (hAB : ∀ f, Tendsto (fun n => lift n A f) atTop (𝓝 (B f))) (f : H) :
    Tendsto (fun n => lift n (NormedSpace.exp ℝ A) f) atTop (𝓝 (NormedSpace.exp ℝ B f)) := by
  have HS : Summable (fun m : ℕ => ((m.factorial:ℝ)⁻¹)*‖A‖^m*‖f‖) := by
    have H' := (NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) ‖A‖).mul_right ‖f‖
    convert H' using 1
    funext m
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((m.factorial:ℝ)⁻¹)),Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg A) _)]
  have H := tendsto_tsum_of_dominated_convergence (𝓕:=atTop)
    (f:=fun n m => ((m.factorial:ℝ)⁻¹) • (lift n (A^m)) f) (g:=fun m => ((m.factorial:ℝ)⁻¹) • (B^m) f) HS ?_ ?_
  · simp_rw [(lift_exp_hasSum A _ f).tsum_eq,(exp_apply_hasSum B f).tsum_eq] at H
    exact H
  · intro m
    exact (lift_pow_strong A B hAB m f).const_smul _
  · filter_upwards with n m
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤((m.factorial:ℝ)⁻¹)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ((lift n (A^m)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((lift_norm n _).trans (norm_pow_le A m)) (norm_nonneg _))

theorem slim_exp_scaled (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) :
    NormedSpace.exp ℝ (s • slim α ha U)=slim α ha (fun u => Real.exp (s*U u)) := by
  apply ContinuousLinearMap.ext
  intro f
  have H1 : ∀ x, Tendsto (fun n => lift n (s • smoothOp α ha U) x) atTop (𝓝 ((s • slim α ha U) x)) := by
    intro x
    simp only [lift_smul,ContinuousLinearMap.smul_apply]
    exact (U_strong α ha U hU x).const_smul _
  have H2 := lift_exp_strong _ _ H1 f
  simp_rw [smooth_exp_scaled α ha U hU s] at H2
  have H3 := U_strong α ha (fun u => Real.exp (s*U u)) (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hU)) f
  exact tendsto_nhds_unique H2 H3

#print axioms lift_exp_hasSum
#print axioms lift_exp_strong
#print axioms slim_exp_scaled
end LogEmbeddingExpStrong
