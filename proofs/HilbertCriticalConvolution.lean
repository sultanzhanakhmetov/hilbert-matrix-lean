import HilbertCriticalFourier
import HilbertCriticalSymbol
import OneSidedConvolution
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalConvolution
open ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingFourierPair LogEmbeddingHilbert LogEmbeddingFunctional ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSmoothSymbol FourierIdentity LogEmbeddingVPair LogEmbeddingVIdentify LogEmbeddingVBound LogEmbeddingVAll OneSidedConvolution HilbertCriticalFourier HilbertCriticalSymbol
set_option maxHeartbeats 1500000

theorem FT_v_crit (ω : ℝ) :
    FT (fun t => (HilbertStatement.v 0 t:ℂ)) ω=(f 0 ω:ℂ) := by
  rw [FT_fourier,fourier_v_zero]
  congr 2
  field_simp [Real.pi_ne_zero]


theorem FTH_convV_crit (x : H) (hx : Integrable (x:ℝ→ℝ))
    (hconv : MemLp (convV 0 (⇑x)) 2 volume) (ω : ℝ) :
    FTH (hconv.toLp (convV 0 (⇑x))) ω=(f 0 ω:ℂ)*FTH x ω := by
  unfold FTH
  have HE : (fun t => ((hconv.toLp (convV 0 (⇑x))) t:ℂ))=ᵐ[volume] CF (convV 0 (⇑x)) := by
    filter_upwards [hconv.coeFn_toLp] with t ht
    simp [CF,ht]
  rw [FT_congr HE,convV_complex]
  have Hv : Integrable (fun t => (HilbertStatement.v 0 t:ℂ)) := Complex.ofRealCLM.integrable_comp (FourierPair.v_integrable 0)
  have Hx : Integrable (CF (⇑x)) := Complex.ofRealCLM.integrable_comp hx
  rw [FT_conv _ _ Hv Hx,FT_v_crit]
  rfl


theorem slim_v_pair_crit (α : ℝ) (hα : 1/2≤α) (x y : H) (g : ℝ→ℝ)
    (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g)
    (hconv : MemLp (convV 0 (⇑x)) 2 volume) :
    ⟪slim α hα (U 0) x,y⟫_ℝ=⟪hconv.toLp (convV 0 (⇑x)),y⟫_ℝ := by
  have H1 := slim_pair α hα (U 0) (U_smooth_zero) x y g hx hg hgc hFg hy
  have Hc : Integrable (⇑(hconv.toLp (convV 0 (⇑x)))) := (convV_integrable 0 _ hx).congr hconv.coeFn_toLp.symm
  have H2 := pairingH _ y g Hc hg hgc hFg hy
  simp_rw [FTH_convV_crit x hx hconv] at H2
  simp_rw [U_res_zero _] at H1
  exact_mod_cast H1.trans H2.symm


theorem slim_v_L1_crit (α : ℝ) (hα : 1/2≤α) (x : H)
    (hx : Integrable (x:ℝ→ℝ)) : ⇑(slim α hα (U 0) x)=ᵐ[volume] convV 0 (⇑x) := by
  have Hc := convV_memLp 0 (⇑x) hx
  have H : ⇑(slim α hα (U 0) x)=ᵐ[volume] ⇑(Hc.toLp (convV 0 (⇑x))) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hglp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have Hp := slim_v_pair_crit α hα x (hglp.toLp g) g hx (hg.continuous.integrable_of_hasCompactSupport hgc)
      hg.continuous (smoothCompact_fourier g hg hgc) hglp.coeFn_toLp Hc
    rw [inner_toLp_ae,inner_toLp_ae] at Hp
    simpa [smul_eq_mul] using Hp
  exact H.trans Hc.coeFn_toLp


theorem slim_v_ae_crit (α : ℝ) (hα : 1/2≤α) (x : H) :
    ⇑(slim α hα (U 0) x)=ᵐ[volume]convV 0 (⇑x) := by
  obtain ⟨z,hz,H⟩ := exists_L1_approx x
  have HT : Tendsto (fun n => slim α hα (U 0) (z n)) atTop (𝓝 (slim α hα (U 0) x)) :=
    (slim α hα (U 0)).continuous.continuousAt.tendsto.comp H
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have Hae := ae_all_iff.mpr (fun n => slim_v_L1_crit α hα (z n) (hz n))
  filter_upwards [Hm,Hae] with t ht hall
  have H' := ((convV_continuous_input 0 t).continuousAt.tendsto.comp H).comp hm.tendsto_atTop
  have HE : (fun i => slim α hα (U 0) (z (m i)) t)=(fun i => convV 0 (⇑(z (m i))) t) := by
    funext i
    exact hall (m i)
  rw [HE] at ht
  exact tendsto_nhds_unique ht H'


theorem convV_memLp_all_crit (α : ℝ) (hα : 1/2≤α) (x : H) :
    MemLp (convV 0 (⇑x)) 2 volume := (memLp_congr_ae (slim_v_ae_crit α hα x)).mp (Lp.memLp (slim α hα (U 0) x))


theorem dominated_memLp_crit (α : ℝ) (hα : 1/2≤α)
    (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hkv : ∀ u,‖k u‖≤HilbertStatement.v 0 u) (x : H) :
    MemLp (conv k (⇑x)) 2 volume := by
  exact (convV_memLp_all_crit α hα (absInput x)).mono'
    (conv_meas k _ hk.aestronglyMeasurable (Lp.aestronglyMeasurable x))
    (Eventually.of_forall (dominated_conv 0 k hk hkv x))

#print axioms FT_v_crit
#print axioms FTH_convV_crit
#print axioms slim_v_pair_crit
#print axioms slim_v_L1_crit
#print axioms slim_v_ae_crit
#print axioms convV_memLp_all_crit
#print axioms dominated_memLp_crit
end HilbertCriticalConvolution
