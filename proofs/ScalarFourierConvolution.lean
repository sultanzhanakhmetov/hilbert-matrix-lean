import FourierPair
import GreenSmoothSymbol
import LogEmbeddingConvAll
import Mathlib.Analysis.Convolution

open Filter Set MeasureTheory Complex
open scoped Topology Convolution FourierTransform
namespace ScalarFourierConvolution
open FourierIdentity GreenSmoothSymbol LogEmbeddingConv
set_option maxHeartbeats 1000000

noncomputable def phase (ω t : ℝ) : ℂ := exp (((-ω*t:ℝ):ℂ)*I)
noncomputable def twist (ω : ℝ) (f : ℝ→ℂ) (t : ℝ) : ℂ := phase ω t*f t
noncomputable def FT (f : ℝ→ℂ) (ω : ℝ) : ℂ := ∫ t : ℝ,twist ω f t

theorem phase_norm (ω t : ℝ) : ‖phase ω t‖=1 := norm_exp_ofReal_mul_I _
theorem phase_add (ω t u : ℝ) : phase ω (t+u)=phase ω t*phase ω u := by
  unfold phase
  rw [← exp_add]
  push_cast
  congr 1
  ring

theorem twist_integrable (ω : ℝ) (f : ℝ→ℂ) (hf : Integrable f) : Integrable (twist ω f) := by
  apply Integrable.mono' hf.norm
  · exact (by unfold phase; fun_prop : Continuous (phase ω)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with t
    rw [twist,norm_mul,phase_norm,one_mul]

noncomputable def convC (f g : ℝ→ℂ) : ℝ→ℂ :=
  f ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] g

theorem convC_apply (f g : ℝ→ℂ) (t : ℝ) : convC f g t=∫ u : ℝ,f u*g (t-u) := rfl

theorem convC_integrable (f g : ℝ→ℂ) (hf : Integrable f) (hg : Integrable g) :
    Integrable (convC f g) := hf.integrable_convolution _ hg

theorem twist_conv (ω : ℝ) (f g : ℝ→ℂ) :
    twist ω (convC f g)=convC (twist ω f) (twist ω g) := by
  funext t
  rw [twist,convC_apply,convC_apply,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [twist]
  rw [show t=u+(t-u) by ring,phase_add]
  -- avoid rewriting the shared argument t in the other factors
  ring

theorem FT_conv (f g : ℝ→ℂ) (hf : Integrable f) (hg : Integrable g) (ω : ℝ) :
    FT (convC f g) ω=FT f ω*FT g ω := by
  unfold FT
  rw [twist_conv]
  exact integral_convolution _ (twist_integrable ω f hf) (twist_integrable ω g hg)

theorem FT_fourier (f : ℝ→ℂ) (ω : ℝ) : FT f ω=𝓕 f (ω/(2*Real.pi)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  unfold FT twist phase
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem FT_v (a : ℝ) (ha : 0<a) (ω : ℝ) :
    FT (fun t => (HilbertStatement.v a t:ℂ)) ω=(f a ω:ℂ) := by
  rw [FT_fourier,FourierPair.fourier_v a ha]
  congr 2
  field_simp [Real.pi_ne_zero]

noncomputable def g0 (t : ℝ) : ℝ := Real.exp (-|t|/2)

theorem g0_integrable : Integrable g0 := by
  convert LogFourierKernel.exp_abs_integrable (1/2) (by norm_num) using 1
  funext t
  unfold g0
  congr 1
  ring

theorem FT_g0 (ω : ℝ) :
    FT (fun t => (g0 t:ℂ)) ω=(res ω:ℂ) := by
  let h := twist ω (fun t => (g0 t:ℂ))
  have Hh : Integrable h := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp g0_integrable)
  have Hhn : Integrable (fun t => h (-t)) := by
    have HH := Hh
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HH
    exact HH.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
  have Hsplit : (∫ t : ℝ,h t)=∫ t in Ioi (0:ℝ),h t+h (-t) := by
    rw [integral_add Hh.integrableOn Hhn.integrableOn,integral_comp_neg_Ioi,neg_zero]
    have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) Hh
    rw [compl_Ioi] at H
    exact H.symm
  change (∫ t,h t)=_
  rw [Hsplit]
  have HE (t : ℝ) (ht : t∈Ioi (0:ℝ)) : h t+h (-t) = ((2*Real.exp (-(1/2:ℝ)*t)*Real.cos (ω*t):ℝ):ℂ) := by
    have ht' : 0<t := ht
    dsimp [h,twist,phase,g0]
    rw [abs_neg,abs_of_pos ht',show -t/2=-(1/2:ℝ)*t by ring,
      show -ω*t= -(ω*t) by ring,show -ω*(-t)=ω*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  have HH := setIntegral_congr_fun (μ:=volume) measurableSet_Ioi (f:=fun t => h t+h (-t))
    (g:=fun t => ((2*Real.exp (-(1/2:ℝ)*t)*Real.cos (ω*t):ℝ):ℂ)) HE
  rw [HH,integral_complex_ofReal]
  norm_cast
  simp_rw [mul_assoc]
  rw [integral_const_mul,LogFourierKernel.cosine_laplace (1/2) ω (by norm_num)]
  unfold res
  field_simp
  <;> ring

#print axioms FT_conv
#print axioms FT_v
#print axioms FT_g0
end ScalarFourierConvolution
