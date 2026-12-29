import FourierIdentity
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace FourierPair
open PositiveHilbertFactor FourierIdentity FourierPositiveFactor

theorem log_abs_bound (h l : ℝ) (hl : 0<l) (hh : l≤h) :
    |Real.log h| ≤ (1+1/l)*|h-1| := by
  have hp : 0<h := hl.trans_le hh
  by_cases H : 1≤h
  · rw [abs_of_nonneg (Real.log_nonneg H),abs_of_nonneg (by linarith : 0≤h-1)]
    have H' := Real.log_le_sub_one_of_pos hp
    nlinarith [mul_nonneg (show 0≤1/l by positivity) (show 0≤h-1 by linarith)]
  · have hh1 : h≤1 := le_of_not_ge H
    rw [abs_of_nonpos (Real.log_nonpos hp.le hh1),abs_of_nonpos (by linarith : h-1≤0),← Real.log_inv]
    have H' := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    calc
      _ ≤ h⁻¹-1 := H'
      _ = (1-h)/h := by field_simp [hp.ne']
      _ ≤ (1-h)/l := div_le_div_of_nonneg_left (by linarith) hl hh
      _ ≤ _ := by rw [show (1+1/l)* -(h-1)=(1-h)+(1-h)/l by ring]; linarith

theorem hX_tail_bound (a x : ℝ) (hx : 1≤x) (hxa : 2*|a| ≤ x) :
    |hX a x-1| ≤ 2*(a^2+1/4)/x^2+4*Real.cosh (Real.pi*a)*Real.exp (-Real.pi*x) := by
  have hxp : 0<x := by linarith
  have hden : 0<x^2-a^2 := by nlinarith [sq_abs a,abs_nonneg a]
  have Hrel := hX_identity a x
  have HE : hX a x-1 =
      (a^2+1/4)/(x^2-a^2) -
        (Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x))*((x^2+1/4)/(x^2-a^2)) := by
    have H0 := (div_eq_iff (show x^2+1/4≠0 by positivity)).mp Hrel
    field_simp [hden.ne',(Real.cosh_pos _).ne'] at H0 ⊢
    nlinarith
  rw [HE]
  have h1 : (a^2+1/4)/(x^2-a^2) ≤ 2*(a^2+1/4)/x^2 := by
    apply (div_le_div_iff₀ hden (sq_pos_of_pos hxp)).mpr
    nlinarith [mul_nonneg (show 0≤x^2-2*a^2 by nlinarith [sq_abs a,abs_nonneg a]) (show 0≤a^2+1/4 by positivity)]
  have h2 : (x^2+1/4)/(x^2-a^2) ≤ 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [sq_abs a,abs_nonneg a]
  have hc : 1/Real.cosh (Real.pi*x) ≤ 2*Real.exp (-Real.pi*x) := by
    apply (div_le_iff₀ (Real.cosh_pos _)).mpr
    rw [Real.cosh_eq,show -Real.pi*x= -(Real.pi*x) by ring,Real.exp_neg]
    have H := mul_inv_cancel₀ (Real.exp_pos (Real.pi*x)).ne'
    nlinarith [sq_nonneg ((Real.exp (Real.pi*x))⁻¹)]
  calc
    _ ≤ |(a^2+1/4)/(x^2-a^2)| + |(Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x))*((x^2+1/4)/(x^2-a^2))| := abs_sub _ _
    _ = (a^2+1/4)/(x^2-a^2)+(Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x))*((x^2+1/4)/(x^2-a^2)) := by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ ≤ _ := by
      apply add_le_add h1
      calc
        _ ≤ (Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x))*2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2*Real.cosh (Real.pi*a)*(1/Real.cosh (Real.pi*x)) := by ring
        _ ≤ 2*Real.cosh (Real.pi*a)*(2*Real.exp (-Real.pi*x)) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by ring

theorem f_integrable_half (a : ℝ) : IntegrableOn (f a) (Ioi 0) := by
  obtain ⟨l,u,hl,H⟩ := hX_bounds a
  let M := max (1:ℝ) (2*|a|)
  have hM : 1≤M := le_max_left _ _
  have hMp : 0<M := by linarith
  rw [← Ioc_union_Ioi_eq_Ioi hMp.le,integrableOn_union]
  constructor
  · exact (f_continuous a).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have Hx : IntegrableOn (fun x : ℝ => 2*(a^2+1/4)/x^2) (Ioi M) := by
      have H' := integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (c:=M) (by norm_num) hMp
      apply (H'.const_mul (2*(a^2+1/4))).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0<x := lt_trans hMp hx
      rw [Real.rpow_neg hx0.le,Real.rpow_two]
      ring
    have He : IntegrableOn (fun x : ℝ => 4*Real.cosh (Real.pi*a)*Real.exp (-Real.pi*x)) (Ioi M) :=
      (integrableOn_exp_mul_Ioi (a:= -Real.pi) (by linarith [Real.pi_pos]) M).const_mul _
    apply Integrable.mono' ((Hx.add He).const_mul (1+1/l)) (f_continuous a).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1≤x := hM.trans hx.le
    have hxa : 2*|a| ≤ x := (le_max_right _ _).trans hx.le
    unfold f
    rw [Real.norm_eq_abs]
    have Hlog := log_abs_bound (hX a x) l hl (H x (by linarith)).1
    exact Hlog.trans (mul_le_mul_of_nonneg_left (hX_tail_bound a x hx1 hxa) (by positivity))

private theorem even_integrable {f : ℝ → ℝ} (he : ∀ x, f (-x)=f x)
    (hf : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hi : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,he,neg_preimage,neg_Iic,neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hf
  have H := integrableOn_union.mpr ⟨hi,hf⟩
  rwa [Iic_union_Ioi,integrableOn_univ] at H

theorem f_integrable (a : ℝ) : Integrable (f a) := even_integrable (f_even a) (f_integrable_half a)

theorem v_even (a t : ℝ) : HilbertStatement.v a (-t)=HilbertStatement.v a t := by
  simp [HilbertStatement.v,abs_neg]

theorem v_integrable (a : ℝ) : Integrable (HilbertStatement.v a) :=
  even_integrable (v_even a) (HilbertStatement.v_integrable a)

theorem v_continuousAt (a t : ℝ) (ht : t≠0) : ContinuousAt (HilbertStatement.v a) t := by
  have h1 : 1-Real.exp (-|t|)≠0 := ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (abs_pos.mpr ht))))
  have h2 : Real.exp (2*|t|)-1≠0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  have H : ContinuousAt (fun s : ℝ =>
      (Real.exp (-3*|s|/2)/(1-Real.exp (-|s|))-2*Real.cos (a*|s|)/(Real.exp (2*|s|)-1))/|s|) t := by
    apply ContinuousAt.div _ _ (abs_ne_zero.mpr ht)
    · exact ((by fun_prop : ContinuousAt (fun s : ℝ => Real.exp (-3*|s|/2)) t).div (by fun_prop) h1).sub
        ((by fun_prop : ContinuousAt (fun s : ℝ => 2*Real.cos (a*|s|)) t).div (by fun_prop) h2)
    · fun_prop
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  simp [HilbertStatement.v,hs]

theorem v_continuous_zero (a : ℝ) : ContinuousAt (HilbertStatement.v a) 0 := by
  have hv0 : 0≤HilbertStatement.v0 a := by unfold HilbertStatement.v0 HilbertStatement.exponent; nlinarith
  have Habs : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
  have Hat : Tendsto (fun t : ℝ => |a*t|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id).abs.continuousAt (x:=(0:ℝ))).tendsto
  have Hbound : Tendsto (fun t : ℝ => (1+a^4+2*HilbertStatement.v0 a)*|t|^2+HilbertStatement.v0 a*|t|)
      (𝓝 0) (𝓝 0) := by
    simpa using ((Habs.pow 2).const_mul (1+a^4+2*HilbertStatement.v0 a)).add
      (Habs.const_mul (HilbertStatement.v0 a))
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ Hbound
  filter_upwards [Habs.eventually_le_const (by norm_num : (0:ℝ)<1),Hat.eventually_le_const (by norm_num : (0:ℝ)<1)] with t ht ha
  rw [Real.norm_eq_abs,show HilbertStatement.v a 0=HilbertStatement.v0 a by simp [HilbertStatement.v]]
  by_cases ht0 : t=0
  · simp [ht0,HilbertStatement.v] <;> positivity
  · have hte : 0 < |t| := abs_pos.mpr ht0
    have Ht : abs (a*|t|) ≤ 1 := by simpa [abs_mul,abs_abs] using ha
    have H := HilbertStatement.v_local_expansion a |t| hte ht Ht
    have E : HilbertStatement.v a t=HilbertStatement.v a |t| := by
      by_cases h : 0≤t
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h),v_even]
    rw [E]
    calc
      _ ≤ |HilbertStatement.v a |t|-HilbertStatement.v0 a*(1-|t|)|+
          |HilbertStatement.v0 a*(1-|t|)-HilbertStatement.v0 a| := abs_sub_le _ _ _
      _ ≤ _ := by
        have H2 : |HilbertStatement.v0 a*(1-|t|)-HilbertStatement.v0 a|=HilbertStatement.v0 a*|t| := by
          rw [show HilbertStatement.v0 a*(1-|t|)-HilbertStatement.v0 a= -(HilbertStatement.v0 a*|t|) by ring,
            abs_neg,abs_of_nonneg (mul_nonneg hv0 (abs_nonneg _))]
        rw [H2]
        exact add_le_add_right H _

theorem v_continuous (a : ℝ) : Continuous (HilbertStatement.v a) :=
  continuous_iff_continuousAt.mpr (fun t => by
    by_cases ht : t=0
    · simpa [ht] using v_continuous_zero a
    · exact v_continuousAt a t ht)

/-- Exact Fourier pair in the normalized mathlib convention. -/
theorem fourier_v (a : ℝ) (ha : 0<a) (w : ℝ) :
    𝓕 (fun t : ℝ => (HilbertStatement.v a t:ℂ)) w=(f a (2*Real.pi*w):ℂ) := by
  let V : ℝ → ℂ := fun t => (HilbertStatement.v a t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable a)
  rw [show (fun t : ℝ => (HilbertStatement.v a t:ℂ))=V by rfl,Real.fourierIntegral_real_eq_integral_exp_smul]
  let G : ℝ → ℂ := fun t => exp (((-2*Real.pi*t*w:ℝ):ℂ)*I) * V t
  change (∫ t : ℝ, G t) = _
  have hg : Integrable G := by
    have hc : Continuous (fun t : ℝ => exp (((-2*Real.pi*t*w:ℝ):ℂ)*I)) := by fun_prop
    apply Integrable.mono' hV.norm (hc.aestronglyMeasurable.mul hV.aestronglyMeasurable)
    filter_upwards with t
    dsimp [G]
    rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
  have hgneg : Integrable (fun t : ℝ => G (-t)) := by
    have HG := hg
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HG
    exact HG.comp_measurable (by fun_prop : Measurable (fun t : ℝ => -t))
  have Hsplit : (∫ t : ℝ, G t) =
      ∫ t in Ioi (0:ℝ), G t+G (-t) := by
    rw [integral_add hg.integrableOn hgneg.integrableOn,integral_comp_neg_Ioi,neg_zero]
    have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hg
    rw [compl_Ioi] at H
    exact H.symm
  rw [Hsplit]
  have E (t : ℝ) : G t+G (-t)=((2*HilbertStatement.v a t*Real.cos ((2*Real.pi*w)*t):ℝ):ℂ) := by
    dsimp [G,V]
    rw [v_even,show -2*Real.pi*t*w= -(2*Real.pi*w*t) by ring,
      show -2*Real.pi*(-t)*w=2*Real.pi*w*t by ring]
    push_cast
    rw [exp_mul_I,exp_mul_I,cos_neg,sin_neg]
    ring
  simp_rw [E,integral_complex_ofReal]
  norm_cast
  rw [← fourier_identity a ha]
  unfold F
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem inverse_fourier_v (a t : ℝ) (ha : 0<a) :
    (HilbertStatement.v a t:ℂ) =
       (2*Real.pi)⁻¹ • ∫ x : ℝ, exp (((x*t:ℝ):ℂ)*I)*(f a x:ℂ) := by
  let V : ℝ → ℂ := fun t => (HilbertStatement.v a t:ℂ)
  have hV : Integrable V := Complex.ofRealCLM.integrable_comp (v_integrable a)
  have HV : (𝓕 V)=fun w : ℝ => (f a (2*Real.pi*w):ℂ) := funext (fourier_v a ha)
  have hF : Integrable (𝓕 V) := by
    rw [HV]
    exact Complex.ofRealCLM.integrable_comp ((integrable_comp_mul_left_iff (f a)
      (show 2*Real.pi≠0 by positivity)).mpr (f_integrable a))
  have H := hV.fourier_inversion hF (Complex.continuous_ofReal.continuousAt.comp ((v_continuous a).continuousAt (x:=t)))
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_real_eq_integral_exp_smul,HV] at H
  change _ = (V t) at H
  change V t = _
  rw [← H]
  let G : ℝ → ℂ := fun x => exp (((x*t:ℝ):ℂ)*I)*(f a x:ℂ)
  have HE : (∫ w : ℝ, exp (((-2*Real.pi*w*(-t):ℝ):ℂ)*I) • (f a (2*Real.pi*w):ℂ)) =
      ∫ w : ℝ, G (2*Real.pi*w) := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [G]
    congr 2 <;> push_cast <;> ring
  rw [HE,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (by positivity : 0<2*Real.pi))]

#print axioms f_integrable
#print axioms fourier_v
#print axioms inverse_fourier_v
#print axioms f_integrable_half
end FourierPair
