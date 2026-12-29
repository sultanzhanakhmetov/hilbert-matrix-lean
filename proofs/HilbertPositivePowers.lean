import HilbertRealFourierConv
import HilbertNegativeEigen
import OneSidedPowerMoments
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPositivePowers
open HilbertRealFourierConv HilbertSpectralInput OneSidedOperators OneSidedConvolution OneSidedWeightedKernel
  OneSidedPowerMoments LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem power_facts (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) (n:ℕ) :
    let V:=Vp a α ha hα
    let x:=(V^n) u
    Integrable (⇑x) ∧ (∀ᵐ t ∂volume,0≤x t) ∧
    (∫ t, x t)=(∫ t,vp a t)^n*(∫ t,u t) ∧
    ∀ ω:ℝ,transform (⇑x) ω=(transform (vp a) ω)^n*transform (⇑u) ω := by
  let V:=Vp a α ha hα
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
    have Hae:⇑(V x)=ᵐ[volume]conv (vp a) (⇑x):=convOp_ae a α ha hα (vp a) (vp_memLp a) (vp_dom a) x
    have HI : Integrable (conv (vp a) (⇑x)):=WeightedConvolution.conv_integrable_real _ _ (vp_integrable a) ih.1
    refine ⟨HI.congr Hae.symm,?_,?_,?_⟩
    · filter_upwards [Hae] with t ht
      rw [ht,conv_apply]
      apply integral_nonneg_of_ae
      have H := (quasiMeasurePreserving_sub_left_of_right_invariant volume t).ae ih.2.1
      filter_upwards [H] with z hz
      exact mul_nonneg (vp_nonneg a z) hz
    · rw [integral_congr_ae Hae,conv_mass _ _ (vp_integrable a) ih.1,ih.2.2.1,pow_succ]
      ring
    · intro ω
      rw [transform_congr _ _ Hae,transform_conv _ _ (vp_integrable a) ih.1 (vp_memLp a) (Lp.memLp x),ih.2.2.2,pow_succ]
      ring

#print axioms power_facts
end HilbertPositivePowers
