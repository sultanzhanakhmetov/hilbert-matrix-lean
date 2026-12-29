import HilbertCriticalKernel
import HilbertCriticalCoercivity
import HilbertReciprocalConvolution
open Filter Set Complex MeasureTheory
open scoped Topology FourierTransform Convolution ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalReciprocalConvolution
open HilbertKernelRegularity HilbertKernelFourier HilbertReciprocalCoercivity ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingFourierPair LogEmbeddingVIdentify LogEmbeddingVAll LogEmbeddingHilbert LogEmbeddingFunctional GreenSmoothSymbol OneSidedConvolution HilbertReciprocalConvolution HilbertCriticalKernel HilbertCriticalCoercivity
set_option maxHeartbeats 1500000
theorem kernel_bdd_crit  : ∃ C>0,∀ t,‖kernel 0 t‖≤C := by
  obtain ⟨C,hC,H⟩:=kernel_bound_crit (1/4) (by norm_num) (by norm_num)
  refine ⟨C,hC,fun t=>?_⟩
  rw [Real.norm_eq_abs]
  exact (H t).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])))


theorem kernel_memLp_crit  : MemLp (kernel 0) 2 volume := by
  have HI := kernel_integrable_crit
  obtain ⟨C,hC,H⟩:=kernel_bdd_crit
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨C,H⟩


theorem conv_integrable_crit  (x : ℝ→ℝ) (hx : Integrable x) :
    Integrable (conv (kernel 0) x) := (kernel_integrable_crit).integrable_convolution _ hx


theorem conv_memLp_crit  (x : ℝ→ℝ) (hx : Integrable x) :
    MemLp (conv (kernel 0) x) 2 volume := by
  have HI := conv_integrable_crit x hx
  obtain ⟨C,hC,H⟩:=kernel_bdd_crit
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simp only [pow_two]
  apply HI.bdd_mul HI.aestronglyMeasurable ?_
  refine ⟨C*(∫ u,‖x u‖),?_⟩
  intro t
  rw [conv_apply]
  calc
    _ ≤ ∫ u:ℝ,‖kernel 0 u*x (t-u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u:ℝ,C*‖x (t-u)‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>norm_nonneg _)) ((hx.norm.comp_sub_left t).const_mul C)
      filter_upwards with u
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (H u) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_sub_left_eq_self (fun u:ℝ=>‖x u‖) volume t


theorem FTH_conv_crit  (x : H) (hx : Integrable (x:ℝ→ℝ))
    (hconv : MemLp (conv (kernel 0) (⇑x)) 2 volume) (ω : ℝ) :
    FTH (hconv.toLp (conv (kernel 0) (⇑x))) ω=
      ((m 0 (res ω)-1:ℝ):ℂ)*FTH x ω := by
  unfold FTH
  have HE : (fun t=>((hconv.toLp (conv (kernel 0) (⇑x))) t:ℂ))=ᵐ[volume] CF (conv (kernel 0) (⇑x)) := by
    filter_upwards [hconv.coeFn_toLp] with t ht
    simp [CF,ht]
  rw [FT_congr HE,conv_cast]
  unfold CF
  have Hk : Integrable (fun t:ℝ=>(kernel 0 t:ℂ)) := Complex.ofRealCLM.integrable_comp (kernel_integrable_crit)
  have Hx : Integrable (fun t:ℝ=>(x t:ℂ)) := Complex.ofRealCLM.integrable_comp hx
  rw [FT_conv _ _ Hk Hx]
  change FT (fun t:ℝ=>(kernel 0 t:ℂ)) ω*FT (CF (⇑x)) ω=_
  rw [FT_kernel_crit ω,m_split 0 (res ω) (res_pos ω).le]
  push_cast
  rw [show FT (CF (⇑x)) ω=FT (fun t:ℝ=>(x t:ℂ)) ω from rfl]

  ring


theorem slim_pair_m_crit (α : ℝ)  (hα : 1/2≤α) (x y : H) (g : ℝ→ℝ)
    (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g)
    (hc : MemLp (conv (kernel 0) (⇑x)) 2 volume) :
    ⟪slim α hα (m 0) x,y⟫_ℝ=⟪x+hc.toLp (conv (kernel 0) (⇑x)),y⟫_ℝ := by
  have H1 := slim_pair α hα (m 0) (m_smooth_crit) x y g hx hg hgc hFg hy
  have Hci : Integrable (⇑(hc.toLp (conv (kernel 0) (⇑x)))) :=
    (conv_integrable_crit _ hx).congr hc.coeFn_toLp.symm
  have Hsum : Integrable (⇑(x+hc.toLp (conv (kernel 0) (⇑x)))) :=
    (hx.add Hci).congr (Lp.coeFn_add x (hc.toLp (conv (kernel 0) (⇑x)))).symm
  have H2 := pairingH _ y g Hsum hg hgc hFg hy
  simp_rw [FTH_add x _ hx Hci,FTH_conv_crit x hx hc] at H2
  have E : (∫ ξ, (m 0 (res (-2*Real.pi*ξ)):ℂ)*FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ)=
      ∫ ξ,(FTH x (-2*Real.pi*ξ)+((m 0 (res (-2*Real.pi*ξ))-1:ℝ):ℂ)*FTH x (-2*Real.pi*ξ))*(𝓕 (CF g)) ξ := by
    apply integral_congr_ae
    filter_upwards with ξ
    push_cast
    ring
  exact_mod_cast H1.trans (E.trans H2.symm)


theorem slim_m_L1_crit (α : ℝ)  (hα : 1/2≤α) (x : H)
    (hx : Integrable (x:ℝ→ℝ)) :
    ⇑(slim α hα (m 0) x)=ᵐ[volume]fun t=>x t+conv (kernel 0) (⇑x) t := by
  let hc:=conv_memLp_crit (⇑x) hx
  have H : ⇑(slim α hα (m 0) x)=ᵐ[volume] ⇑(x+hc.toLp (conv (kernel 0) (⇑x))) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hglp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have Hp := slim_pair_m_crit α hα x (hglp.toLp g) g hx (hg.continuous.integrable_of_hasCompactSupport hgc)
      hg.continuous (smoothCompact_fourier g hg hgc) hglp.coeFn_toLp hc
    rw [inner_toLp_ae,inner_toLp_ae] at Hp
    simpa [smul_eq_mul] using Hp
  filter_upwards [H,Lp.coeFn_add x (hc.toLp (conv (kernel 0) (⇑x))),hc.coeFn_toLp] with t h1 h2 h3
  rw [h1,h2,Pi.add_apply,h3]


theorem kernel_row_memLp_crit  (t : ℝ) :
    MemLp (fun u=>kernel 0 (t-u)) 2 volume := memLp_translate (kernel_memLp_crit) t


noncomputable def rowK_crit (t : ℝ) : H :=
  (kernel_row_memLp_crit t).toLp (fun u=>kernel 0 (t-u))

theorem conv_inner_crit  (t : ℝ) (x : H) :
    conv (kernel 0) (⇑x) t=⟪x,rowK_crit t⟫_ℝ := by
  rw [rowK_crit,inner_toLp_ae,conv_apply]
  have H := integral_sub_left_eq_self (fun u=>kernel 0 u*x (t-u)) volume t
  rw [← H]
  apply integral_congr_ae
  filter_upwards with u
  rw [show t-(t-u)=u by ring]


theorem conv_continuous_input_crit  (t : ℝ) :
    Continuous (fun x:H=>conv (kernel 0) (⇑x) t) := by
  simp_rw [conv_inner_crit t]
  exact continuous_id.inner continuous_const


theorem slim_m_ae_crit (α : ℝ)  (hα : 1/2≤α) (x : H) :
    ⇑(slim α hα (m 0) x)=ᵐ[volume]fun t=>x t+conv (kernel 0) (⇑x) t := by
  obtain ⟨z,hz,H⟩:=exists_L1_approx x
  let A:=slim α hα (m 0)-1
  have HT : Tendsto (fun n=>A (z n)) atTop (𝓝 (A x)) :=
    A.continuous.continuousAt.tendsto.comp H
  obtain ⟨j,hj,J⟩:=(tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have HE (n:ℕ) : ⇑(A (z n))=ᵐ[volume]conv (kernel 0) (⇑(z n)) := by
    have Ha := slim_m_L1_crit α hα (z n) (hz n)
    change ⇑(slim α hα (m 0) (z n)-z n)=ᵐ[volume]conv (kernel 0) (⇑(z n))
    filter_upwards [Ha,Lp.coeFn_sub (slim α hα (m 0) (z n)) (z n)] with t h1 h2
    rw [h2]
    try simp only [Pi.sub_apply]
    rw [h1]
    try simp only [Pi.sub_apply]
    ring
  have HA := ae_all_iff.mpr HE
  have HX : ⇑(A x)=ᵐ[volume]conv (kernel 0) (⇑x) := by
    filter_upwards [J,HA] with t ht hall
    have H' := ((conv_continuous_input_crit t).continuousAt.tendsto.comp H).comp hj.tendsto_atTop
    have E : (fun n=>A (z (j n)) t)=(fun n=>conv (kernel 0) (⇑(z (j n))) t) := funext (fun n=>hall (j n))
    rw [E] at ht
    exact tendsto_nhds_unique ht H'
  change ⇑(slim α hα (m 0) x-x)=ᵐ[volume]conv (kernel 0) (⇑x) at HX
  filter_upwards [HX,Lp.coeFn_sub (slim α hα (m 0) x) x] with t h1 h2
  rw [h2] at h1
  simp only [Pi.sub_apply] at h1
  linarith

#print axioms kernel_bdd_crit
#print axioms kernel_memLp_crit
#print axioms conv_integrable_crit
#print axioms conv_memLp_crit
#print axioms FTH_conv_crit
#print axioms slim_pair_m_crit
#print axioms slim_m_L1_crit
#print axioms kernel_row_memLp_crit
#print axioms conv_inner_crit
#print axioms conv_continuous_input_crit
#print axioms slim_m_ae_crit
end HilbertCriticalReciprocalConvolution
