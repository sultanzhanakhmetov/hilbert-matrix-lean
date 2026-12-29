import HilbertPositiveExpFourier
import HilbertExpSourceFourier
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal InnerProductSpace
namespace HilbertInverseFourier
open HilbertPositiveExpFourier HilbertExpSourceFourier HilbertInverseExpAction HilbertNegativeEigen
  HilbertRealFourierConv HilbertSpectralInput ScalarFourierConvolution HilbertReciprocalCoercivity
  OneSidedOperators OneSidedExpFactor LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem inverse_fourier (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) u)) :
    Integrable (HilbertHalflineInput.ext q) ∧ ∀ ω:ℝ,
    transform (HilbertHalflineInput.ext q) ω=
      (Real.exp (moment a):ℂ)*Complex.exp (transform (vp a) ω)*((1/2:ℂ)-(ω:ℂ)*I)⁻¹ := by
  obtain ⟨H1,HF⟩:=positive_exp_fourier a α ha hα u hu
  have HA := inverse_action a α ha hα u hu
  rw [HA] at hq
  have HE : HilbertHalflineInput.ext q=ᵐ[volume](fun t=>Real.exp (moment a)*Ap a α ha hα 1 u t) :=
    hq.trans (Lp.coeFn_smul (Real.exp (moment a)) (Ap a α ha hα 1 u))
  refine ⟨(H1.const_mul _).congr HE.symm,?_⟩
  intro ω
  rw [transform_congr _ _ HE]
  have Hmul : transform (fun t=>Real.exp (moment a)*Ap a α ha hα 1 u t) ω =
      (Real.exp (moment a):ℂ)*transform (⇑(Ap a α ha hα 1 u)) ω := by
    unfold transform FT twist
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    push_cast
    ring
  rw [Hmul,HF,transform_congr _ _ hu,source_transform]
  ring

#print axioms inverse_fourier
end HilbertInverseFourier
