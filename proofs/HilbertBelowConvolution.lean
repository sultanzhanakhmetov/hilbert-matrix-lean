import HilbertBelowFourierPair
import HilbertBelowLp
import HilbertBelowKernelSign
import OneSidedConvolution
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertBelowConvolution
open ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingFourierPair LogEmbeddingHilbert LogEmbeddingFunctional HilbertBelowSymbol HilbertBelowSymbolDerivative GreenSmoothSymbol LogEmbeddingVPair LogEmbeddingVIdentify LogEmbeddingVBound LogEmbeddingVAll OneSidedConvolution HilbertBelowFourierPair HilbertBelowKernel HilbertBelowLp HilbertBelowIntegrable HilbertBelowKernelSign
set_option maxHeartbeats 1500000

theorem FT_v_below (d ω : ℝ) (hd:0<d) (hd1:d<1) :
    FT (fun t => (w d t:ℂ)) ω=(f (Real.cos (Real.pi*d)) ω:ℂ) := by
  rw [FT_fourier,fourier_w d _ hd hd1]
  congr 2
  field_simp [Real.pi_ne_zero]


theorem conv_complex (k x:ℝ→ℝ):CF (conv k x)=convC (CF k) (CF x):=by
  funext t
  unfold CF
  rw [conv_apply,convC_apply,← integral_complex_ofReal]
  congr 1
  funext u
  push_cast
  ring

theorem FTH_convV_below (d:ℝ) (hd:0<d) (hd1:d<1) (x : H) (hx : Integrable (x:ℝ→ℝ))
    (hconv : MemLp (conv (w d) (⇑x)) 2 volume) (ω : ℝ) :
    FTH (hconv.toLp (conv (w d) (⇑x))) ω=(f (Real.cos (Real.pi*d)) ω:ℂ)*FTH x ω := by
  unfold FTH
  have HE : (fun t => ((hconv.toLp (conv (w d) (⇑x))) t:ℂ))=ᵐ[volume] CF (conv (w d) (⇑x)) := by
    filter_upwards [hconv.coeFn_toLp] with t ht
    simp [CF,ht]
  rw [FT_congr HE,conv_complex]
  have Hv : Integrable (fun t => (w d t:ℂ)) := Complex.ofRealCLM.integrable_comp (w_integrable d hd hd1)
  have Hx : Integrable (CF (⇑x)) := Complex.ofRealCLM.integrable_comp hx
  change FT (convC (fun t=> (w d t:ℂ)) (CF (⇑x))) ω=_ 
  rw [FT_conv _ _ Hv Hx,FT_v_below d _ hd hd1]
  rfl


theorem slim_v_pair_below (d:ℝ) (hd:0<d) (hd1:d<1) (α : ℝ) (hα : 1/2≤α) (x y : H) (g : ℝ→ℝ)
    (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g)
    (hconv : MemLp (conv (w d) (⇑x)) 2 volume) :
    ⟪slim α hα (U (Real.cos (Real.pi*d))) x,y⟫_ℝ=⟪hconv.toLp (conv (w d) (⇑x)),y⟫_ℝ := by
  have H1 := slim_pair α hα (U (Real.cos (Real.pi*d))) (U_smooth _ (cos_pi_lt_one d hd hd1)) x y g hx hg hgc hFg hy
  have Hc : Integrable (⇑(hconv.toLp (conv (w d) (⇑x)))) := ((w_integrable d hd hd1).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hx).congr hconv.coeFn_toLp.symm
  have H2 := pairingH _ y g Hc hg hgc hFg hy
  simp_rw [FTH_convV_below d hd hd1 x hx hconv] at H2
  simp_rw [U_res] at H1
  exact_mod_cast H1.trans H2.symm


theorem slim_v_L1_below (d:ℝ) (hd:0<d) (hd1:d<1) (α : ℝ) (hα : 1/2≤α) (x : H)
    (hx : Integrable (x:ℝ→ℝ)) : ⇑(slim α hα (U (Real.cos (Real.pi*d))) x)=ᵐ[volume] conv (w d) (⇑x) := by
  have Hc := conv_memLp_L1 d hd hd1 x hx
  have H : ⇑(slim α hα (U (Real.cos (Real.pi*d))) x)=ᵐ[volume] ⇑(Hc.toLp (conv (w d) (⇑x))) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hglp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have Hp := slim_v_pair_below d hd hd1 α hα x (hglp.toLp g) g hx (hg.continuous.integrable_of_hasCompactSupport hgc)
      hg.continuous (smoothCompact_fourier g hg hgc) hglp.coeFn_toLp Hc
    rw [inner_toLp_ae,inner_toLp_ae] at Hp
    simpa [smul_eq_mul] using Hp
  exact H.trans Hc.coeFn_toLp


theorem slim_v_ae_below (d:ℝ) (hd:0<d) (hd1:d<1) (α : ℝ) (hα : 1/2≤α) (x : H) :
    ⇑(slim α hα (U (Real.cos (Real.pi*d))) x)=ᵐ[volume]conv (w d) (⇑x) := by
  obtain ⟨z,hz,H⟩ := exists_L1_approx x
  have HT : Tendsto (fun n => slim α hα (U (Real.cos (Real.pi*d))) (z n)) atTop (𝓝 (slim α hα (U (Real.cos (Real.pi*d))) x)) :=
    (slim α hα (U (Real.cos (Real.pi*d)))).continuous.continuousAt.tendsto.comp H
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have Hae := ae_all_iff.mpr (fun n => slim_v_L1_below d hd hd1 α hα (z n) (hz n))
  filter_upwards [Hm,Hae] with t ht hall
  have H' := ((conv_continuous_input d t hd hd1).continuousAt.tendsto.comp H).comp hm.tendsto_atTop
  have HE : (fun i => slim α hα (U (Real.cos (Real.pi*d))) (z (m i)) t)=(fun i => conv (w d) (⇑(z (m i))) t) := by
    funext i
    exact hall (m i)
  rw [HE] at ht
  exact tendsto_nhds_unique ht H'


theorem convV_memLp_all_below (d:ℝ) (hd:0<d) (hd1:d<1) (α : ℝ) (hα : 1/2≤α) (x : H) :
    MemLp (conv (w d) (⇑x)) 2 volume := (memLp_congr_ae (slim_v_ae_below d hd hd1 α hα x)).mp (Lp.memLp (slim α hα (U (Real.cos (Real.pi*d))) x))



#print axioms FT_v_below
#print axioms FTH_convV_below
#print axioms slim_v_pair_below
#print axioms slim_v_L1_below
#print axioms slim_v_ae_below
#print axioms convV_memLp_all_below
end HilbertBelowConvolution
