import TraceGammaIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace LogFourierKernel
open TraceGammaIntegral
set_option maxHeartbeats 1000000

noncomputable def v (s c t : ℝ) : ℝ :=
  -(∫ a in Icc s c, Real.exp (-a*|t|))

noncomputable def symbol (s c x : ℝ) : ℝ :=
  Real.log ((x^2+s^2)/(x^2+c^2))

theorem v_eq {s c t : ℝ} (hsc : s≤c) (ht : 0<t) :
    v s c t=(Real.exp (-c*t)-Real.exp (-s*t))/t := by
  unfold v
  rw [abs_of_pos ht,integral_Icc_eq_integral_Ioo,← frullani_param hsc ht]
  unfold frullani
  ring

theorem v_even (s c t : ℝ) : v s c (-t)=v s c t := by simp [v]

theorem v_continuous (s c : ℝ) : Continuous (v s c) := by
  unfold v
  apply Continuous.neg
  exact continuous_parametric_integral_of_continuous (by
    change Continuous (fun z : ℝ×ℝ => Real.exp (-z.2*|z.1|))
    fun_prop) isCompact_Icc

theorem v_bound {s c : ℝ} (hsc : s≤c) (t : ℝ) :
    |v s c t|≤(c-s)*Real.exp (-s*|t|) := by
  unfold v
  rw [abs_neg,abs_of_nonneg (setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.exp_nonneg _))]
  have HI : IntegrableOn (fun a : ℝ => Real.exp (-a*|t|)) (Icc s c) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hsc]
    exact (by fun_prop : Continuous (fun a : ℝ => Real.exp (-a*|t|))).intervalIntegrable s c
  have Hconst : IntegrableOn (fun _ : ℝ => Real.exp (-s*|t|)) (Icc s c) := integrableOn_const (by simp)
  have H := setIntegral_mono_on HI Hconst measurableSet_Icc (fun a ha => by
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (abs_nonneg t)]))
  rw [setIntegral_const,Real.volume_real_Icc_of_le hsc,smul_eq_mul] at H
  exact H

theorem exp_abs_integrable (s : ℝ) (hs : 0<s) : Integrable (fun t : ℝ => Real.exp (-s*|t|)) := by
  have H := integrableOn_exp_mul_Ioi (show -s<0 by linarith) 0
  have H' := integrableOn_exp_mul_Iic (show 0<s from hs) 0
  have H1 : IntegrableOn (fun t : ℝ => Real.exp (-s*|t|)) (Ioi 0) :=
    H.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have H2 : IntegrableOn (fun t : ℝ => Real.exp (-s*|t|)) (Iic 0) :=
    H'.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; congr 1; ring) measurableSet_Iic
  rw [← integrableOn_univ,← Iic_union_Ioi]
  exact H2.union H1

theorem v_integrable (s c : ℝ) (hs : 0<s) (hsc : s≤c) : Integrable (v s c) := by
  apply Integrable.mono' ((exp_abs_integrable s hs).const_mul (c-s)) (v_continuous s c).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact v_bound hsc t

theorem cosine_laplace (a x : ℝ) (ha : 0<a) :
    (∫ t in Ioi (0:ℝ), Real.exp (-a*t)*Real.cos (x*t))=a/(a^2+x^2) := by
  let z : ℂ := -(a:ℂ)+(x:ℂ)*I
  have hz : z.re<0 := by simp [z]; linarith
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have H := congrArg Complex.re (integral_exp_mul_complex_Ioi hz 0)
  rw [← RCLike.re_to_complex,← integral_re hi] at H
  have E (t : ℝ) : RCLike.re (Complex.exp (z*(t:ℂ))) = Real.exp (-a*t)*Real.cos (x*t) := by
    rw [RCLike.re_to_complex,Complex.exp_re,show (z*(t:ℂ)).re= -a*t by simp [z,Complex.mul_re],
      show (z*(t:ℂ)).im=x*t by simp [z,Complex.mul_im]]
  simp_rw [E] at H
  rw [H]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,Complex.div_re,Complex.neg_re,one_re,Complex.neg_im,one_im,
    Complex.normSq_apply]
  simp [z]
  ring

theorem rational_integral (s c x : ℝ) (hs : 0<s) (hsc : s≤c) :
    (∫ a in Ioo s c, a/(a^2+x^2)) =
      (Real.log (c^2+x^2)-Real.log (s^2+x^2))/2 := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hsc]
  have H (a : ℝ) (ha : a ∈ uIcc s c) :
      HasDerivAt (fun y : ℝ => Real.log (y^2+x^2)/2) (a/(a^2+x^2)) a := by
    rw [uIcc_of_le hsc] at ha
    have hp : 0<a := hs.trans_le ha.1
    have hd : 0<a^2+x^2 := by positivity
    have HD := (((hasDerivAt_id a).pow 2).add_const (x^2)).log hd.ne'
    convert HD.div_const 2 using 1 <;> simp <;> ring
  have hcont : ContinuousOn (fun a : ℝ => a/(a^2+x^2)) (uIcc s c) := by
    apply continuousOn_id.div (by fun_prop)
    intro a ha
    rw [uIcc_of_le hsc] at ha
    have hp : 0<a := hs.trans_le ha.1
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt H hcont.intervalIntegrable]
  ring

theorem cosine_v (s c x : ℝ) (hs : 0<s) (hsc : s≤c) :
    2*(∫ t in Ioi (0:ℝ), v s c t*Real.cos (x*t))=symbol s c x := by
  let μ := volume.restrict (Ioo s c)
  let ν := volume.restrict (Ioi (0:ℝ))
  have hm : Integrable (fun z : ℝ×ℝ => (1:ℝ)*Real.exp (-s*z.2)) (μ.prod ν) :=
    (integrable_const (μ:=μ) (1:ℝ)).mul_prod (integrableOn_exp_mul_Ioi (show -s<0 by linarith) 0)
  have hf : Continuous (fun z : ℝ×ℝ => Real.exp (-z.1*z.2)*Real.cos (x*z.2)) := by fun_prop
  have hi : Integrable (fun z : ℝ×ℝ => Real.exp (-z.1*z.2)*Real.cos (x*z.2)) (μ.prod ν) := by
    apply Integrable.mono' hm hf.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (by apply measurableSet_le <;> fun_prop)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),one_mul]
    calc
      _ ≤ Real.exp (-a*t)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [mul_one]
        apply Real.exp_le_exp.mpr
        have ht0 : 0<t := ht
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.1.le) ht0.le]
  have H := integral_integral_swap (μ:=μ) (ν:=ν) (f:=fun a t : ℝ => Real.exp (-a*t)*Real.cos (x*t)) hi
  change (∫ a in Ioo s c, ∫ t in Ioi (0:ℝ), Real.exp (-a*t)*Real.cos (x*t)) =
    ∫ t in Ioi (0:ℝ), ∫ a in Ioo s c, Real.exp (-a*t)*Real.cos (x*t) at H
  have HL : (∫ a in Ioo s c, ∫ t in Ioi (0:ℝ), Real.exp (-a*t)*Real.cos (x*t)) =
      (Real.log (c^2+x^2)-Real.log (s^2+x^2))/2 := by
    rw [← rational_integral s c x hs hsc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    exact cosine_laplace a x (hs.trans ha.1)
  have HR : (∫ t in Ioi (0:ℝ), ∫ a in Ioo s c, Real.exp (-a*t)*Real.cos (x*t)) =
      -(∫ t in Ioi (0:ℝ), v s c t*Real.cos (x*t)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (∫ a in Ioo s c, Real.exp (-a*t)*Real.cos (x*t))= -(v s c t*Real.cos (x*t))
    rw [integral_mul_const]
    unfold v
    rw [abs_of_pos ht,integral_Icc_eq_integral_Ioo]
    ring
  rw [HL,HR] at H
  unfold symbol
  have hc : 0<c := hs.trans_le hsc
  rw [Real.log_div (by positivity) (by positivity),add_comm (x^2) (s^2),add_comm (x^2) (c^2)]
  linarith


theorem symbol_integrable (s c : ℝ) (hs : 0<s) (hsc : s≤c) : Integrable (symbol s c) := by
  have hc : 0<c := hs.trans_le hsc
  have HI : Integrable (fun x : ℝ => (1+(x/s)^2)⁻¹) := by
    have H := (integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹)
      (show s⁻¹≠0 by positivity)).mpr integrable_inv_one_add_sq
    simpa only [div_eq_mul_inv,mul_comm] using H
  have HC : 0≤(c^2-s^2)/s^2 := by exact div_nonneg (by nlinarith) (sq_nonneg _)
  apply Integrable.mono' (HI.const_mul ((c^2-s^2)/s^2))
  · exact (by unfold symbol; fun_prop : Measurable (symbol s c)).aestronglyMeasurable
  · filter_upwards with x
    have hnum : 0<x^2+s^2 := by positivity
    have hden : 0<x^2+c^2 := by positivity
    have Hle : (x^2+s^2)/(x^2+c^2)≤1 := (div_le_one hden).mpr (by nlinarith)
    have H : Real.log ((x^2+s^2)/(x^2+c^2))≤0 := Real.log_nonpos (by positivity) Hle
    unfold symbol
    rw [Real.norm_eq_abs,abs_of_nonpos H]
    rw [← Real.log_inv,inv_div]
    have HH := Real.log_le_sub_one_of_pos (show 0<(x^2+c^2)/(x^2+s^2) by positivity)
    refine HH.trans_eq ?_
    field_simp [hs.ne',hnum.ne']
    <;> ring

theorem fourier_v (s c : ℝ) (hs : 0<s) (hsc : s≤c) (w : ℝ) :
    𝓕 (fun t : ℝ => (v s c t:ℂ)) w=(symbol s c (2*Real.pi*w):ℂ) := by
  let V : ℝ → ℂ := fun t => (v s c t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable s c hs hsc)
  rw [show (fun t : ℝ => (v s c t:ℂ))=V by rfl,Real.fourierIntegral_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun t => Complex.exp (((-2*Real.pi*t*w:ℝ):ℂ)*I)*V t
  change (∫ t : ℝ, G t)=_
  have hg : Integrable G := by
    have hc : Continuous (fun t : ℝ => Complex.exp (((-2*Real.pi*t*w:ℝ):ℂ)*I)) := by fun_prop
    apply Integrable.mono' hV.norm (hc.aestronglyMeasurable.mul hV.aestronglyMeasurable)
    filter_upwards with t
    dsimp [G]
    rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
  have hgneg : Integrable (fun t : ℝ => G (-t)) := by
    have HG := hg
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HG
    exact HG.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
  have Hsplit : (∫ t : ℝ, G t)=∫ t in Ioi (0:ℝ), G t+G (-t) := by
    rw [integral_add hg.integrableOn hgneg.integrableOn,integral_comp_neg_Ioi,neg_zero]
    have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hg
    rw [compl_Ioi] at H
    exact H.symm
  rw [Hsplit]
  have E (t : ℝ) : G t+G (-t)=((2*v s c t*Real.cos ((2*Real.pi*w)*t):ℝ):ℂ) := by
    dsimp [G,V]
    rw [v_even,show -2*Real.pi*t*w= -(2*Real.pi*w*t) by ring,
      show -2*Real.pi*(-t)*w=2*Real.pi*w*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  simp_rw [E,integral_complex_ofReal]
  norm_cast
  rw [← cosine_v s c (2*Real.pi*w) hs hsc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

/-- Exact inverse Fourier transform of log((x²+s²)/(x²+c²)) in the
article's angular-frequency normalization. -/
theorem inverse_fourier_v (s c t : ℝ) (hs : 0<s) (hsc : s≤c) :
    (v s c t:ℂ) =
      (2*Real.pi)⁻¹ • ∫ x : ℝ, Complex.exp (((x*t:ℝ):ℂ)*I)*(symbol s c x:ℂ) := by
  let V : ℝ → ℂ := fun t => (v s c t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable s c hs hsc)
  have HV : (𝓕 V)=fun w : ℝ => (symbol s c (2*Real.pi*w):ℂ) := funext (fourier_v s c hs hsc)
  have hF : Integrable (𝓕 V) := by
    rw [HV]
    exact Complex.ofRealCLM.integrable_comp ((integrable_comp_mul_left_iff (symbol s c)
      (show 2*Real.pi≠0 by positivity)).mpr (symbol_integrable s c hs hsc))
  have H := hV.fourier_inversion hF (Complex.continuous_ofReal.continuousAt.comp ((v_continuous s c).continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul,HV] at H
  change _ = (V t) at H
  change V t = _
  rw [← H]
  let G : ℝ → ℂ := fun x => Complex.exp (((x*t:ℝ):ℂ)*I)*(symbol s c x:ℂ)
  have HE : (∫ w : ℝ, Complex.exp (((-2*Real.pi*w*(-t):ℝ):ℂ)*I) • (symbol s c (2*Real.pi*w):ℂ)) =
      ∫ w : ℝ, G (2*Real.pi*w) := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [G]
    congr 2 <;> push_cast <;> ring
  rw [HE,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]

#print axioms symbol_integrable
#print axioms fourier_v
#print axioms inverse_fourier_v
#print axioms v_continuous
#print axioms cosine_laplace
#print axioms cosine_v
end LogFourierKernel
