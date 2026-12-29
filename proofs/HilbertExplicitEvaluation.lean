import HilbertCosineTransform
import HilbertSpectralEvaluation
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal
namespace HilbertExplicitEvaluation
open HilbertSpectralEvaluation HilbertCosineTransform HilbertInverseFourier HilbertLeadingSum
  HilbertSpectralInput HilbertTailFinal HilbertActualTailOperator HilbertNegativeEigen
  HilbertRealFourierConv HilbertWaveDensity HilbertReciprocalCoercivity OneSidedOperators
  LogEmbeddingHilbert
set_option maxHeartbeats 1500000

noncomputable def continuousAmplitude (a:ℝ):ℂ :=
  (Real.exp (moment a):ℂ)*Complex.exp (transform (vp a) a)*((1/2:ℂ)-(a:ℂ)*I)⁻¹

theorem explicit_evaluation (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      let x:=Ring.inverse (Ktail a α hα n) (source α hα n)
      let f:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*x j
      Summable f ∧
      |(∑' j:ℕ,f j)-2*‖B α a‖*(Complex.exp ((angle a α N:ℂ)*I)*continuousAmplitude a).re|≤C/N^2 := by
  obtain ⟨uH,q,C,hC,hu,hq,H⟩:=spectral_evaluation a α ha hα
  obtain ⟨hqI,HF⟩:=inverse_fourier a α ha hα uH hu q hq
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn hN
  obtain ⟨HS,HE⟩:=Hn hN
  refine ⟨HS,?_⟩
  rw [cosine_transform q hqI a (angle a α (anchor α n)),HF a] at HE
  exact HE

#print axioms explicit_evaluation
end HilbertExplicitEvaluation
