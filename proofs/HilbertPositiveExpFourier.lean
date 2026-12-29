import HilbertSeriesFourier
import HilbertPositivePowers
import HilbertInverseExpAction
open Filter Set MeasureTheory Complex NormedSpace
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPositiveExpFourier
open HilbertSeriesFourier HilbertPositivePowers HilbertRealFourierConv HilbertSpectralInput
  OneSidedOperators OneSidedExpFactor LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem positive_exp_fourier (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    Integrable (⇑(Ap a α ha hα 1 u)) ∧ ∀ ω:ℝ,
      transform (⇑(Ap a α ha hα 1 u)) ω=Complex.exp (transform (vp a) ω)*transform (⇑u) ω := by
  let V:=Vp a α ha hα
  let x:=fun n:ℕ=>((n.factorial:ℝ)⁻¹) • (V^n) u
  let y:=Ap a α ha hα 1 u
  have HX:HasSum x y := by
    have Hsum:=((ContinuousLinearMap.apply ℝ H u).hasSum (NormedSpace.expSeries_summable' (𝕂:=ℝ) V).hasSum)
    unfold y Ap
    rw [one_smul,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=H→L[ℝ] H)) V]
    simpa only [x,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using Hsum
  have HP(n:ℕ):Integrable (⇑((V^n) u)) ∧ (∀ᵐ t ∂volume,0≤(V^n) u t) ∧
      (∫ t,(V^n) u t)=(∫ t,vp a t)^n*(∫ t,u t) ∧
      ∀ ω:ℝ,transform (⇑((V^n) u)) ω=(transform (vp a) ω)^n*transform (⇑u) ω :=
    power_facts a α ha hα u hu n
  have HI(n:ℕ):Integrable (⇑(x n)) := by
    apply Integrable.congr ((HP n).1.const_mul ((n.factorial:ℝ)⁻¹))
    exact (Lp.coeFn_smul ((n.factorial:ℝ)⁻¹) ((V^n) u)).symm
  have Hmass (n:ℕ):(∫ t,‖x n t‖)=((∫ t,vp a t)^n/(n.factorial:ℝ))*(∫ t,u t) := by
    have E : ∀ᵐ t ∂volume,‖x n t‖=((n.factorial:ℝ)⁻¹)*((V^n) u t) := by
      filter_upwards [Lp.coeFn_smul ((n.factorial:ℝ)⁻¹) ((V^n) u),(HP n).2.1] with t h1 h2
      change ‖x n t‖=_
      rw [show x n t=(((n.factorial:ℝ)⁻¹) • (V^n) u:H) t from rfl,h1,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [integral_congr_ae E,integral_const_mul,(HP n).2.2.1]
    ring
  have HS : Summable (fun n=>∫ t,‖x n t‖) := by
    simp_rw [Hmass]
    exact (Real.summable_pow_div_factorial (∫ t,vp a t)).mul_right _
  obtain ⟨HY,HF⟩:=fourier_series x y HX HI HS
  refine ⟨HY,?_⟩
  intro ω
  rw [HF]
  have E (n:ℕ):transform (⇑(x n)) ω= ((n.factorial:ℂ)⁻¹)*(transform (vp a) ω)^n*transform (⇑u) ω := by
    have Hae : ⇑(x n)=ᵐ[volume](fun t=>((n.factorial:ℝ)⁻¹)*((V^n) u t)) := Lp.coeFn_smul _ _
    rw [transform_congr _ _ Hae]
    have Hmul : transform (fun t=>((n.factorial:ℝ)⁻¹)*((V^n) u t)) ω =
        ((n.factorial:ℂ)⁻¹)*transform (⇑((V^n) u)) ω := by
      unfold transform ScalarFourierConvolution.FT ScalarFourierConvolution.twist
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      push_cast
      ring
    rw [Hmul,(HP n).2.2.2]
    ring
  simp_rw [E]
  rw [tsum_mul_right]
  congr 1
  rw [Complex.exp_eq_exp_ℂ,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ) (𝔸:=ℂ)) (transform (vp a) ω)]
  rfl

#print axioms positive_exp_fourier
end HilbertPositiveExpFourier
