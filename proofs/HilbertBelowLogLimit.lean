import HilbertBelowNonlinear
import HilbertBelowLinearTrace
import HilbertBelowGram
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HilbertBelowLogLimit
open HilbertBelowNonlinear HilbertBelowLinearTrace HilbertBelowGram HilbertBelowSymbol HilbertBelowSymbolDerivative HilbertBelowAbelNormalized HilbertBelowOffDiagonalMoment HilbertBelowKernel
open LogEmbeddingHilbert LogEmbeddingFiniteDerivative GreenSmoothFunctional GreenTraceShift FiniteExpDerivative
set_option maxHeartbeats 1500000

theorem trace_compression_B (a α : ℝ) (hα : 1/2≤α) (n : ℕ) :
    (compression (sb n) (B a α hα)).trace=
      ∑ j∈Finset.range n, ⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ := by
  unfold Matrix.trace compression sb
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [canonicalBasis_apply]
  rfl

theorem logdet_below (a α:ℝ) (ha:0<a) (ha1:a<1) (hα:1/2≤α):
    Tendsto (fun n:ℕ=>Real.log (HilbertStatement.detHilbert n α (Real.cos (Real.pi*a)))-w0 a*Real.log (n:ℝ)) atTop
      (𝓝 (L a+J a (α-1/2)+Qw a)):=by
  obtain ⟨k,b,hb⟩:=exists_hilbertBasis (𝕜:=ℝ) (E:=H)
  have H:=(nonlinear_limit_below a ha ha1 α hα b).add (HilbertBelowLinearTrace.linear_trace a α ha ha1 hα)
  rw [show Qw a+(L a+J a (α-1/2))=L a+J a (α-1/2)+Qw a by ring] at H
  apply H.congr
  intro n
  unfold finiteCorrection
  change Real.log ((expCompression (sb n) (B a α hα) 1).det)-1*(compression (sb n) (B a α hα)).trace+
    ((∑ j∈Finset.range n,⟪canonicalBasis j,B a α hα (canonicalBasis j)⟫_ℝ)-w0 a*Real.log (n:ℝ))=_
  rw [trace_compression_B]
  have E:(expCompression (sb n) (B a α hα) 1).det=HilbertStatement.detHilbert n α (Real.cos (Real.pi*a)):=
    exp_compression_det _ α (cos_pi_lt_one a ha ha1) hα n
  rw [E]
  ring

#print axioms trace_compression_B
#print axioms logdet_below
end HilbertBelowLogLimit
