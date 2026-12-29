import HilbertKernelFourier
import HilbertReciprocalCoercivity
import LogEmbeddingVAll
import OneSidedConvolution
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform ENNReal InnerProductSpace Convolution
namespace HilbertReciprocalConvolution
open HilbertKernelRegularity HilbertKernelFourier HilbertReciprocalCoercivity
  ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingFourierPair
  LogEmbeddingVIdentify LogEmbeddingVAll LogEmbeddingHilbert LogEmbeddingFunctional
  GreenSmoothSymbol OneSidedConvolution
set_option maxHeartbeats 1500000

theorem kernel_bdd (a : ℝ) (ha : 0<a) : ∃ C>0,∀ t,‖kernel a t‖≤C := by
  obtain ⟨C,hC,H⟩:=kernel_bound a (1/4) ha (by norm_num) (by norm_num)
  refine ⟨C,hC,fun t=>?_⟩
  rw [Real.norm_eq_abs]
  exact (H t).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])))

theorem kernel_memLp (a : ℝ) (ha : 0<a) : MemLp (kernel a) 2 volume := by
  have HI := kernel_integrable a ha
  obtain ⟨C,hC,H⟩:=kernel_bdd a ha
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨C,H⟩

theorem conv_integrable (a : ℝ) (ha : 0<a) (x : ℝ→ℝ) (hx : Integrable x) :
    Integrable (conv (kernel a) x) := (kernel_integrable a ha).integrable_convolution _ hx

theorem conv_memLp (a : ℝ) (ha : 0<a) (x : ℝ→ℝ) (hx : Integrable x) :
    MemLp (conv (kernel a) x) 2 volume := by
  have HI := conv_integrable a ha x hx
  obtain ⟨C,hC,H⟩:=kernel_bdd a ha
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simp only [pow_two]
  apply HI.bdd_mul HI.aestronglyMeasurable ?_
  refine ⟨C*(∫ u,‖x u‖),?_⟩
  intro t
  rw [conv_apply]
  calc
    _ ≤ ∫ u:ℝ,‖kernel a u*x (t-u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u:ℝ,C*‖x (t-u)‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>norm_nonneg _)) ((hx.norm.comp_sub_left t).const_mul C)
      filter_upwards with u
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (H u) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_sub_left_eq_self (fun u:ℝ=>‖x u‖) volume t

theorem conv_cast (a : ℝ) (x : ℝ→ℝ) : CF (conv (kernel a) x)=convC (CF (kernel a)) (CF x) := by
  funext t
  exact (conv_complex (kernel a) x t).symm

theorem FTH_conv (a : ℝ) (ha : 0<a) (x : H) (hx : Integrable (x:ℝ→ℝ))
    (hconv : MemLp (conv (kernel a) (⇑x)) 2 volume) (ω : ℝ) :
    FTH (hconv.toLp (conv (kernel a) (⇑x))) ω=
      ((m a (res ω)-1:ℝ):ℂ)*FTH x ω := by
  unfold FTH
  have HE : (fun t=>((hconv.toLp (conv (kernel a) (⇑x))) t:ℂ))=ᵐ[volume] CF (conv (kernel a) (⇑x)) := by
    filter_upwards [hconv.coeFn_toLp] with t ht
    simp [CF,ht]
  rw [FT_congr HE,conv_cast]
  unfold CF
  have Hk : Integrable (fun t:ℝ=>(kernel a t:ℂ)) := Complex.ofRealCLM.integrable_comp (kernel_integrable a ha)
  have Hx : Integrable (fun t:ℝ=>(x t:ℂ)) := Complex.ofRealCLM.integrable_comp hx
  rw [FT_conv _ _ Hk Hx]
  change FT (fun t:ℝ=>(kernel a t:ℂ)) ω*FT (CF (⇑x)) ω=_
  rw [FT_kernel a ω ha,m_split a (res ω) (res_pos ω).le]
  push_cast
  rw [show FT (CF (⇑x)) ω=FT (fun t:ℝ=>(x t:ℂ)) ω from rfl]

  ring

theorem slim_pair_m (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x y : H) (g : ℝ→ℝ)
    (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g)
    (hc : MemLp (conv (kernel a) (⇑x)) 2 volume) :
    ⟪slim α hα (m a) x,y⟫_ℝ=⟪x+hc.toLp (conv (kernel a) (⇑x)),y⟫_ℝ := by
  have H1 := slim_pair α hα (m a) (m_smooth a ha) x y g hx hg hgc hFg hy
  have Hci : Integrable (⇑(hc.toLp (conv (kernel a) (⇑x)))) :=
    (conv_integrable a ha _ hx).congr hc.coeFn_toLp.symm
  have Hsum : Integrable (⇑(x+hc.toLp (conv (kernel a) (⇑x)))) :=
    (hx.add Hci).congr (Lp.coeFn_add x (hc.toLp (conv (kernel a) (⇑x)))).symm
  have H2 := pairingH _ y g Hsum hg hgc hFg hy
  simp_rw [FTH_add x _ hx Hci,FTH_conv a ha x hx hc] at H2
  have E : (∫ ξ, (m a (res (-2*Real.pi*ξ)):ℂ)*FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ)=
      ∫ ξ,(FTH x (-2*Real.pi*ξ)+((m a (res (-2*Real.pi*ξ))-1:ℝ):ℂ)*FTH x (-2*Real.pi*ξ))*(𝓕 (CF g)) ξ := by
    apply integral_congr_ae
    filter_upwards with ξ
    push_cast
    ring
  exact_mod_cast H1.trans (E.trans H2.symm)

theorem slim_m_L1 (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H)
    (hx : Integrable (x:ℝ→ℝ)) :
    ⇑(slim α hα (m a) x)=ᵐ[volume]fun t=>x t+conv (kernel a) (⇑x) t := by
  let hc:=conv_memLp a ha (⇑x) hx
  have H : ⇑(slim α hα (m a) x)=ᵐ[volume] ⇑(x+hc.toLp (conv (kernel a) (⇑x))) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hglp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have Hp := slim_pair_m a α ha hα x (hglp.toLp g) g hx (hg.continuous.integrable_of_hasCompactSupport hgc)
      hg.continuous (smoothCompact_fourier g hg hgc) hglp.coeFn_toLp hc
    rw [inner_toLp_ae,inner_toLp_ae] at Hp
    simpa [smul_eq_mul] using Hp
  filter_upwards [H,Lp.coeFn_add x (hc.toLp (conv (kernel a) (⇑x))),hc.coeFn_toLp] with t h1 h2 h3
  rw [h1,h2,Pi.add_apply,h3]

theorem kernel_row_memLp (a : ℝ) (ha : 0<a) (t : ℝ) :
    MemLp (fun u=>kernel a (t-u)) 2 volume := memLp_translate (kernel_memLp a ha) t

noncomputable def rowK (a : ℝ) (ha : 0<a) (t : ℝ) : H :=
  (kernel_row_memLp a ha t).toLp (fun u=>kernel a (t-u))

theorem conv_inner (a : ℝ) (ha : 0<a) (t : ℝ) (x : H) :
    conv (kernel a) (⇑x) t=⟪x,rowK a ha t⟫_ℝ := by
  rw [rowK,inner_toLp_ae,conv_apply]
  have H := integral_sub_left_eq_self (fun u=>kernel a u*x (t-u)) volume t
  rw [← H]
  apply integral_congr_ae
  filter_upwards with u
  rw [show t-(t-u)=u by ring]

theorem conv_continuous_input (a : ℝ) (ha : 0<a) (t : ℝ) :
    Continuous (fun x:H=>conv (kernel a) (⇑x) t) := by
  simp_rw [conv_inner a ha t]
  exact continuous_id.inner continuous_const

theorem slim_m_ae (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H) :
    ⇑(slim α hα (m a) x)=ᵐ[volume]fun t=>x t+conv (kernel a) (⇑x) t := by
  obtain ⟨z,hz,H⟩:=exists_L1_approx x
  let A:=slim α hα (m a)-1
  have HT : Tendsto (fun n=>A (z n)) atTop (𝓝 (A x)) :=
    A.continuous.continuousAt.tendsto.comp H
  obtain ⟨j,hj,J⟩:=(tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have HE (n:ℕ) : ⇑(A (z n))=ᵐ[volume]conv (kernel a) (⇑(z n)) := by
    have Ha := slim_m_L1 a α ha hα (z n) (hz n)
    change ⇑(slim α hα (m a) (z n)-z n)=ᵐ[volume]conv (kernel a) (⇑(z n))
    filter_upwards [Ha,Lp.coeFn_sub (slim α hα (m a) (z n)) (z n)] with t h1 h2
    rw [h2]
    try simp only [Pi.sub_apply]
    rw [h1]
    try simp only [Pi.sub_apply]
    ring
  have HA := ae_all_iff.mpr HE
  have HX : ⇑(A x)=ᵐ[volume]conv (kernel a) (⇑x) := by
    filter_upwards [J,HA] with t ht hall
    have H' := ((conv_continuous_input a ha t).continuousAt.tendsto.comp H).comp hj.tendsto_atTop
    have E : (fun n=>A (z (j n)) t)=(fun n=>conv (kernel a) (⇑(z (j n))) t) := funext (fun n=>hall (j n))
    rw [E] at ht
    exact tendsto_nhds_unique ht H'
  change ⇑(slim α hα (m a) x-x)=ᵐ[volume]conv (kernel a) (⇑x) at HX
  filter_upwards [HX,Lp.coeFn_sub (slim α hα (m a) x) x] with t h1 h2
  rw [h2] at h1
  simp only [Pi.sub_apply] at h1
  linarith

#print axioms slim_pair_m
#print axioms slim_m_L1
#print axioms slim_m_ae
end HilbertReciprocalConvolution

