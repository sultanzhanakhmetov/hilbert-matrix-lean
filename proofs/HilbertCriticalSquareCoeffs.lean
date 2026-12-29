import HilbertCriticalSquareSpectralInput
import HilbertSquareSampling
import HilbertWeightedEvaluationSeries
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalSquareCoeffs
open HilbertWeightedEvaluationSeries HilbertSpectralInverseInput HilbertSpectralInput HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertTailSchurEstimate HilbertCriticalSquareSpectralInput HilbertSquareSampling
set_option maxHeartbeats 1500000
theorem square_coeffs_crit (α : ℝ)  (hα:1/2≤α) :
    ∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail 0 α hα n) (source α hα n)
      ∃ y:Seq,∀ j,y j=(1+t N j)^2*x j := by
  obtain ⟨uH,q,q1,q2,δ,D,C,hδ,hD,hC,Hu,Hq,Hpt,Hq1,Hq2,Hqb,H⟩:=spectral_square_inverse_input_crit α hα
  filter_upwards [H] with n Hn hN
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨x,y,hx,hy,_⟩:=square_actual_sampling δ D hδ hD.le q (fun t ht=>(Hqb t ht).1) (anchor α n) hN
  refine ⟨e+y,?_⟩
  intro j
  rw [lp.coeFn_add,Pi.add_apply,he,hy,hx]
  ring

#print axioms square_coeffs_crit
end HilbertCriticalSquareCoeffs
