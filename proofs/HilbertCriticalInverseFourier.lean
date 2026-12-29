import HilbertCriticalWienerHopf
import HilbertInverseFourier
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalInverseFourier
open HilbertSeriesFourier HilbertPositivePowers HilbertRealFourierConv HilbertSpectralInput OneSidedOperators OneSidedConvolution OneSidedWeightedKernel OneSidedPowerMoments LogEmbeddingHilbert OneSidedExpFactor HilbertPositiveExpFourier HilbertExpSourceFourier HilbertInverseExpAction HilbertNegativeEigen ScalarFourierConvolution HilbertReciprocalCoercivity HilbertInverseFourier HilbertCriticalOneSided HilbertCriticalExpFactor HilbertCriticalWienerHopf
set_option maxHeartbeats 1500000
theorem power_facts_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (n:ℕ) :
    let V:=Vp_crit α hα
    let x:=(V^n) u
    Integrable (⇑x) ∧ (∀ᵐ t ∂volume,0≤x t) ∧
    (∫ t, x t)=(∫ t,vp 0 t)^n*(∫ t,u t) ∧
    ∀ ω:ℝ,transform (⇑x) ω=(transform (vp 0) ω)^n*transform (⇑u) ω := by
  let V:=Vp_crit α hα
  have hU:Integrable (⇑u) := by
    apply Integrable.congr _ hu.symm
    unfold HilbertHalflineInput.ext spectralU
    rw [integrable_indicator_iff measurableSet_Ici]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (by
      convert integrableOn_exp_mul_Ioi (show -(1/2:ℝ)<0 by norm_num) 0 using 1
      funext t;congr 1;ring)
  have hUpos:∀ᵐ t ∂volume,0≤u t:=by
    filter_upwards [hu] with t ht
    rw [ht]
    by_cases H:t∈Ici (0:ℝ)
    · simp [HilbertHalflineInput.ext,Set.indicator_of_mem H,spectralU,Real.exp_nonneg]
    · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem H]
  induction n with
  | zero=>simpa [V,pow_zero,ContinuousLinearMap.one_apply] using And.intro hU (And.intro hUpos (And.intro (show (∫ t,u t)=(∫ t,u t) from rfl) (fun ω:ℝ=>show transform (⇑u) ω=transform (⇑u) ω from rfl)))
  | succ n ih=>
    dsimp only at ih ⊢
    let x:=(V^n) u
    have E:(V^(n+1)) u=V x:=by rw [pow_succ',ContinuousLinearMap.mul_apply]
    rw [E]
    have Hae:⇑(V x)=ᵐ[volume]conv (vp 0) (⇑x):=convOp_ae_crit α hα (vp 0) (vp_memLp 0) (vp_dom 0) x
    have HI : Integrable (conv (vp 0) (⇑x)):=WeightedConvolution.conv_integrable_real _ _ (vp_integrable 0) ih.1
    refine ⟨HI.congr Hae.symm,?_,?_,?_⟩
    · filter_upwards [Hae] with t ht
      rw [ht,conv_apply]
      apply integral_nonneg_of_ae
      have H := (quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae ih.2.1
      filter_upwards [H] with z hz
      exact mul_nonneg (vp_nonneg 0 z) hz
    · rw [integral_congr_ae Hae,conv_mass _ _ (vp_integrable 0) ih.1,ih.2.2.1,pow_succ]
      ring
    · intro ω
      rw [transform_congr _ _ Hae,transform_conv _ _ (vp_integrable 0) ih.1 (vp_memLp 0) (Lp.memLp x),ih.2.2.2,pow_succ]
      ring


theorem positive_exp_fourier_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    Integrable (⇑(Ap_crit α hα 1 u)) ∧ ∀ ω:ℝ,
      transform (⇑(Ap_crit α hα 1 u)) ω=Complex.exp (transform (vp 0) ω)*transform (⇑u) ω := by
  let V:=Vp_crit α hα
  let x:=fun n:ℕ=>((n.factorial:ℝ)⁻¹) • (V^n) u
  let y:=Ap_crit α hα 1 u
  have HX:HasSum x y := by
    have Hsum:=((ContinuousLinearMap.apply ℝ H u).hasSum (NormedSpace.expSeries_summable' (𝕂:=ℝ) V).hasSum)
    unfold y Ap_crit
    rw [one_smul,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=H→L[ℝ] H)) V]
    simpa only [x,ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using Hsum
  have HP(n:ℕ):Integrable (⇑((V^n) u)) ∧ (∀ᵐ t ∂volume,0≤(V^n) u t) ∧
      (∫ t,(V^n) u t)=(∫ t,vp 0 t)^n*(∫ t,u t) ∧
      ∀ ω:ℝ,transform (⇑((V^n) u)) ω=(transform (vp 0) ω)^n*transform (⇑u) ω :=
    power_facts_crit α hα u hu n
  have HI(n:ℕ):Integrable (⇑(x n)) := by
    apply Integrable.congr ((HP n).1.const_mul ((n.factorial:ℝ)⁻¹))
    exact (Lp.coeFn_smul ((n.factorial:ℝ)⁻¹) ((V^n) u)).symm
  have Hmass (n:ℕ):(∫ t,‖x n t‖)=((∫ t,vp 0 t)^n/(n.factorial:ℝ))*(∫ t,u t) := by
    have E : ∀ᵐ t ∂volume,‖x n t‖=((n.factorial:ℝ)⁻¹)*((V^n) u t) := by
      filter_upwards [Lp.coeFn_smul ((n.factorial:ℝ)⁻¹) ((V^n) u),(HP n).2.1] with t h1 h2
      change ‖x n t‖=_
      rw [show x n t=(((n.factorial:ℝ)⁻¹) • (V^n) u:H) t from rfl,h1,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [integral_congr_ae E,integral_const_mul,(HP n).2.2.1]
    ring
  have HS : Summable (fun n=>∫ t,‖x n t‖) := by
    simp_rw [Hmass]
    exact (Real.summable_pow_div_factorial (∫ t,vp 0 t)).mul_right _
  obtain ⟨HY,HF⟩:=fourier_series x y HX HI HS
  refine ⟨HY,?_⟩
  intro ω
  rw [HF]
  have E (n:ℕ):transform (⇑(x n)) ω= ((n.factorial:ℂ)⁻¹)*(transform (vp 0) ω)^n*transform (⇑u) ω := by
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
  rw [Complex.exp_eq_exp_ℂ,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℂ) (𝔸:=ℂ)) (transform (vp 0) ω)]
  rfl


theorem inverse_fourier_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (q:ℝ→ℝ)
    (hq:HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf 0 α hα) u)) :
    Integrable (HilbertHalflineInput.ext q) ∧ ∀ ω:ℝ,
    transform (HilbertHalflineInput.ext q) ω=
      (Real.exp (moment 0):ℂ)*Complex.exp (transform (vp 0) ω)*((1/2:ℂ)-(ω:ℂ)*I)⁻¹ := by
  obtain ⟨H1,HF⟩:=positive_exp_fourier_crit α hα u hu
  have HA := inverse_action_crit α hα u hu
  rw [HA] at hq
  have HE : HilbertHalflineInput.ext q=ᵐ[volume](fun t=>Real.exp (moment 0)*Ap_crit α hα 1 u t) :=
    hq.trans (Lp.coeFn_smul (Real.exp (moment 0)) (Ap_crit α hα 1 u))
  refine ⟨(H1.const_mul _).congr HE.symm,?_⟩
  intro ω
  rw [transform_congr _ _ HE]
  have Hmul : transform (fun t=>Real.exp (moment 0)*Ap_crit α hα 1 u t) ω =
      (Real.exp (moment 0):ℂ)*transform (⇑(Ap_crit α hα 1 u)) ω := by
    unfold transform FT twist
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    push_cast
    ring
  rw [Hmul,HF,transform_congr _ _ hu,source_transform]
  ring

#print axioms power_facts_crit
#print axioms positive_exp_fourier_crit
#print axioms inverse_fourier_crit
end HilbertCriticalInverseFourier
