import HilbertEvaluationBound
import HilbertSpectralInverseInput
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalSquareEvalError
open HilbertEvaluationBound HilbertSpectralInverseInput HilbertSpectralInput HilbertActualQuadrature
  HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow
set_option maxHeartbeats 1500000

theorem eval_square_residual (a α:ℝ) (n:ℕ) (q:ℝ→ℝ) (x e v:Seq)
    (hN:1≤anchor α n)
    (he:∀ j,e j=(1+t (anchor α n) j)^2*(x j-sample (anchor α n) q j))
    (hv:∀ j,v j=DualHahnCore.q α (a^2) (n+j)/(1+t (anchor α n) j)^2) :
    Summable (fun j:ℕ=> DualHahnCore.q α (a^2) (n+j)*(x j-sample (anchor α n) q j)) ∧
    |∑' j:ℕ,DualHahnCore.q α (a^2) (n+j)*(x j-sample (anchor α n) q j)|≤‖v‖*‖e‖ := by
  have H (j:ℕ) : ⟪v j,e j⟫_ℝ=DualHahnCore.q α (a^2) (n+j)*(x j-sample (anchor α n) q j) := by
    rw [RCLike.inner_apply',hv,he]
    change (DualHahnCore.q α (a^2) (n+j)/(1+t (anchor α n) j)^2)*((1+t (anchor α n) j)^2*(x j-sample (anchor α n) q j))=_
    have hp:0<1+t (anchor α n) j:=by linarith [node_nonneg (anchor α n) (by linarith) j]
    field_simp [hp.ne']
  have HE:=lp.summable_inner (𝕜:=ℝ) v e
  simp_rw [H] at HE
  refine ⟨HE,?_⟩
  have Hinner:=norm_inner_le_norm (𝕜:=ℝ) v e
  rw [lp.inner_eq_tsum,Real.norm_eq_abs] at Hinner
  simpa only [H] using Hinner

#print axioms eval_square_residual
end HilbertCriticalSquareEvalError
