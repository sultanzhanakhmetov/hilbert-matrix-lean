import LogEmbeddingLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingConvAll
open LogEmbeddingDominated LogEmbeddingOffDiagonal LogEmbeddingHilbert LogEmbeddingOperator LogEmbeddingConv LogEmbeddingLimit
set_option maxHeartbeats 1000000

theorem k_row_memLp (t : ℝ) : MemLp (k t) 2 volume := by
  have Hm : AEStronglyMeasurable (k t) volume := (by unfold k; fun_prop : Continuous (k t)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq Hm]
  have HI := (LogFourierKernel.exp_abs_integrable 1 (by norm_num)).const_mul (Real.exp |t|)
  apply Integrable.mono' HI (Hm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  unfold k
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have HH := abs_sub_le u t 0
  simp only [sub_zero,abs_sub_comm u t] at HH
  push_cast
  linarith

theorem k_mul_integrable (t : ℝ) (f : H) : Integrable (fun u => k t u*f u) := by
  have H' := (Lp.memLp f).mul' (k_row_memLp t) (r:=1)
  exact memLp_one_iff_integrable.mp H'

theorem kernel_integral_limit_L2 (α : ℝ) (ha : 1/2≤α) (f : H) (t : ℝ) :
    Tendsto (fun n => ∫ u, embedded α n t u*f u) atTop (𝓝 (conv f t)) := by
  have Hm (n : ℕ) : AEStronglyMeasurable (fun u : ℝ => embedded α n t u*f u) volume :=
    ((embedded_measurable α n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have HI := (k_mul_integrable t f).norm.const_mul 16
  have HDb (n : ℕ) : ∀ᵐ u : ℝ ∂volume, ‖embedded α n t u*f u‖≤16*‖k t u*f u‖ := by
    filter_upwards with u
    simp only [norm_mul,Real.norm_eq_abs,k,abs_of_pos (Real.exp_pos _)]
    have H := mul_le_mul_of_nonneg_right (embedded_bound α ha n t u) (norm_nonneg (f u))
    convert H using 1 <;> simp [Real.norm_eq_abs] <;> ring
  have Hlim : ∀ᵐ u : ℝ ∂volume, Tendsto (fun n => embedded α n t u*f u) atTop (𝓝 (k t u*f u)) := by
    filter_upwards with u
    exact (embedded_tendsto α ha t u).mul_const (f u)
  exact tendsto_integral_filter_of_dominated_convergence (l:=atTop) (F:=fun n u => embedded α n t u*f u)
    (f:=fun u => k t u*f u) (fun u => 16*‖k t u*f u‖) (Eventually.of_forall Hm)
    (Eventually.of_forall HDb) HI Hlim

theorem limOp_ae (α : ℝ) (ha : 1/2≤α) (f : H) : ⇑(limOp α ha f)=ᵐ[volume] conv f := by
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp (K_strong α ha f)).exists_seq_tendsto_ae
  have Hae := ae_all_iff.mpr (fun n => kernel_apply_ae α ha n f)
  filter_upwards [Hm,Hae] with t ht hall
  have H' := (kernel_integral_limit_L2 α ha f t).comp hm.tendsto_atTop
  have HE : (fun i => K α ha (m i) f t)=(fun i => ∫ u, embedded α (m i) t u*f u) := by
    funext i
    exact hall (m i)
  rw [HE] at ht
  exact tendsto_nhds_unique ht H'

#print axioms k_row_memLp
#print axioms kernel_integral_limit_L2
#print axioms limOp_ae
end LogEmbeddingConvAll
