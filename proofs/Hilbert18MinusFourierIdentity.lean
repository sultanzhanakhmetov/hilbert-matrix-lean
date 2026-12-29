import HilbertBelowSymbolDerivative
import Hilbert18MinusSine
import Hilbert18MinusFourierDerivative
open Set Filter MeasureTheory Complex
open scoped Topology FourierTransform
namespace Hilbert18MinusFourierIdentity
open HilbertBelowSymbol HilbertBelowSymbolDerivative Hilbert18MinusKernel Hilbert18MinusIntegrable Hilbert18MinusFourierDerivative HilbertShiftedCot
set_option maxHeartbeats 1500000

theorem derivatives_agree (d x:ℝ) (hd:0≤d) (hd1:True) (hx:0<x):
    deriv (F d) x = deriv (f (beta d)) x:=by
  rw [(F_deriv d x hd hd1).deriv,(f_deriv _ x (beta_lt_one d)).deriv,Hilbert18MinusSine.sine_w_series]
  have H1:=Hilbert18MinusSine.tanh_series_all x
  have H2:=Hilbert18MinusSine.shift_series (x+d)
  have H3:=Hilbert18MinusSine.shift_series (x-d)
  let p:=Real.pi*(x+d)/2
  let q:=Real.pi*(x-d)/2
  have Hx:Real.pi*x=p+q:=by dsimp [p,q];ring
  have Hd:Real.pi*d=p-q:=by dsimp [p,q];ring
  have Hp:0<Real.cosh p:=Real.cosh_pos _
  have Hq:0<Real.cosh q:=Real.cosh_pos _
  have E:Real.pi*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x)-beta d)=
      Real.pi/2*(Real.sinh p/Real.cosh p)+Real.pi/2*(Real.sinh q/Real.cosh q):=by
    unfold beta
    rw [Hx,Hd,Real.cosh_add,Real.cosh_sub,Real.sinh_add]
    have He:Real.cosh p*Real.cosh q+Real.sinh p*Real.sinh q - -(Real.cosh p*Real.cosh q-Real.sinh p*Real.sinh q)=2*Real.cosh p*Real.cosh q:=by ring
    rw [He]
    field_simp [Hp.ne',Hq.ne']
    <;> ring
  change 2*FourierPositiveFactor.S 1 2 (x+d)=Real.pi/2*(Real.sinh p/Real.cosh p) at H2
  change 2*FourierPositiveFactor.S 1 2 (x-d)=Real.pi/2*(Real.sinh q/Real.cosh q) at H3
  rw [E]
  linarith only [H1,H2,H3]

theorem F_continuous (d:ℝ) (hd:0≤d) (hd1:True):Continuous (F d):=
  continuous_iff_continuousAt.mpr (fun x=>(F_deriv d x hd hd1).continuousAt)

theorem f_continuous (β:ℝ) (hβ:β<1):Continuous (f β):=
  continuous_iff_continuousAt.mpr (fun x=>(f_deriv β x hβ).continuousAt)

theorem F_limit (a : ℝ) (ha:0≤a) (ha1:True) : Tendsto (F a) atTop (𝓝 0) := by
  let h : ℝ → ℂ := (Ioi (0:ℝ)).indicator (fun t => (w a t:ℂ))
  have hw : Integrable h := by
    unfold h
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact Complex.ofRealCLM.integrable_comp (w_integrable_half a ha ha1)
  have H := (Real.zero_at_infty_fourierIntegral h).comp
    ((tendsto_id.atTop_div_const (show 0<2*Real.pi by positivity)).mono_right atTop_le_cocompact)
  have H' := (Complex.continuous_re.continuousAt (x:=0)).tendsto.comp H
  have HT := H'.const_mul (2:ℝ)
  simp only [Function.comp_def,Complex.zero_re,mul_zero] at HT
  apply HT.congr
  intro x
  have hE : (∫ t : ℝ, exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • h t).re =
      ∫ t in Ioi (0:ℝ), w a t*Real.cos (x*t) := by
    have hg : Integrable (fun t : ℝ => exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • h t) := by
      have hcont : Continuous (fun t : ℝ => exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I)) := by fun_prop
      apply Integrable.mono' hw.norm (hcont.aestronglyMeasurable.smul hw.aestronglyMeasurable)
      filter_upwards with t
      rw [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have Hr := integral_re hg
    change (∫ t : ℝ, (exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • h t).re) = (∫ t : ℝ, exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • h t).re at Hr
    rw [← Hr,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [h,Set.indicator_of_mem ht,smul_eq_mul,Complex.mul_re,ofReal_re,ofReal_im,
        Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero]
      rw [show -2*Real.pi*t*(x/(2*Real.pi))= -(x*t) by field_simp [Real.pi_ne_zero]<;> ring,Real.cos_neg]
      ring
    · simp [h,Set.indicator_of_notMem ht]
  simp only [id_eq]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,hE]
  rfl

theorem F_even (a x : ℝ) : F a (-x)=F a x := by
  unfold F
  simp_rw [neg_mul,Real.cos_neg]

theorem fourier_identity (d x:ℝ) (hd:0≤d) (hd1:True) : F d x=f (beta d) x := by
  have hdF : Differentiable ℝ (F d) := fun x => (F_deriv d x hd hd1).differentiableAt
  have h_outer : DifferentiableOn ℝ (f (beta d)) (Ioi 0) := by
    intro x hx
    have hx' : 0<x := hx
    exact (f_deriv (beta d) x (beta_lt_one d)).differentiableAt.differentiableWithinAt
  have h_eq : EqOn (deriv (F d)) (deriv (f (beta d))) (Ioi 0) := by
    intro x hx
    exact derivatives_agree d x hd hd1 hx
  obtain ⟨k,hk⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hdF.differentiableOn h_outer h_eq
  have hk0 : k=0 := by
    have H : Tendsto (fun x => f (beta d) x+k) atTop (𝓝 k) := by
      simpa using (f_limit (beta d)).add_const k
    have HH : Tendsto (F d) atTop (𝓝 k) := H.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
      exact (hk hy).symm)
    exact (tendsto_nhds_unique (F_limit d hd hd1) HH).symm
  have h_outer_eq : EqOn (F d) (f (beta d)) (Ioi 0) := by simpa [hk0] using hk
  have h_outer_closed : EqOn (F d) (f (beta d)) (Ici 0) := by
    have Hclosed := isClosed_eq (F_continuous d hd hd1) (f_continuous (beta d) (beta_lt_one d))
    have H := Hclosed.closure_subset_iff.mpr h_outer_eq
    rw [closure_Ioi] at H
    exact H
  by_cases hx:0≤x
  · exact h_outer_closed hx
  · rw [← F_even d x,← f_even (beta d) x]
    exact h_outer_closed (show -x∈Ici (0:ℝ) from by change 0≤-x;linarith)


#print axioms derivatives_agree
#print axioms F_limit
#print axioms fourier_identity
end Hilbert18MinusFourierIdentity
