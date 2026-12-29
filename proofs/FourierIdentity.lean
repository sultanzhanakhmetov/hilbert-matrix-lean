import FourierPositiveFactor
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace FourierIdentity
open PositiveHilbertFactor FourierPositiveFactor

theorem log_sd_deriv (z : ℝ) (hz : z≠0) :
    HasDerivAt (fun z => Real.log (sd z))
      (c*Real.cosh (c*z)/Real.sinh (c*z)-1/z) z := by
  have hs : Real.sinh (c*z)≠0 := by
    intro h
    exact hz ((mul_eq_zero.mp (Real.sinh_eq_zero.mp h)).resolve_left c_pos.ne')
  have Hs := (Real.hasDerivAt_log hs).comp z ((Real.hasDerivAt_sinh (c*z)).comp z ((hasDerivAt_id z).const_mul c))
  have Ht := (Real.hasDerivAt_log hz)
  have H := Hs.sub Ht
  have H' : HasDerivAt (fun z => Real.log (Real.sinh (c*z))-Real.log z)
      (c*Real.cosh (c*z)/Real.sinh (c*z)-1/z) z := by
    convert H using 1 <;> simp [id] <;> ring
  apply H'.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  have hsy : Real.sinh (c*y)≠0 := by
    intro h
    exact hy ((mul_eq_zero.mp (Real.sinh_eq_zero.mp h)).resolve_left c_pos.ne')
  simp [sd,hy,Real.log_div hsy hy]

noncomputable def f (a x : ℝ) : ℝ := Real.log (hX a x)

theorem f_log_formula (a x : ℝ) :
    f a x=Real.log 2+Real.log (x^2+1/4)+Real.log (sd (x+a))+Real.log (sd (x-a))-
      Real.log (Real.cosh (Real.pi*x)) := by
  unfold f hX
  have hp : x^2+1/4≠0 := by positivity
  have h2 : (2:ℝ)≠0 := by norm_num
  have h1 := (sd_pos (x+a)).ne'
  have h3 := (sd_pos (x-a)).ne'
  rw [Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hp) h1) h3) (Real.cosh_pos _).ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero h2 hp) h1) h3,
    Real.log_mul (mul_ne_zero h2 hp) h1,
    Real.log_mul h2 hp]

theorem f_deriv (a x : ℝ) (hxa : x+a≠0) (hxb : x-a≠0) :
    HasDerivAt (f a)
      (2*x/(x^2+1/4)+
       (c*Real.cosh (c*(x+a))/Real.sinh (c*(x+a))-1/(x+a))+
       (c*Real.cosh (c*(x-a))/Real.sinh (c*(x-a))-1/(x-a))-
       Real.pi*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x))) x := by
  have H1 := (Real.hasDerivAt_log (show x^2+1/4≠0 by positivity)).comp x
    (((hasDerivAt_id x).pow 2).add_const (1/4))
  have H2 := (log_sd_deriv (x+a) hxa).comp x ((hasDerivAt_id x).add_const a)
  have H3 := (log_sd_deriv (x-a) hxb).comp x ((hasDerivAt_id x).sub_const a)
  have H4 := (Real.hasDerivAt_log (Real.cosh_pos (Real.pi*x)).ne').comp x
    ((Real.hasDerivAt_cosh (Real.pi*x)).comp x ((hasDerivAt_id x).const_mul Real.pi))
  have H := ((((H1.const_add (Real.log 2)).add H2).add H3).sub H4)
  have E : f a = fun z => Real.log 2+Real.log (z^2+1/4)+Real.log (sd (z+a))+Real.log (sd (z-a))-
      Real.log (Real.cosh (Real.pi*z)) := funext (f_log_formula a)
  rw [E]
  convert H using 1 <;> simp [id] <;> ring

theorem derivatives_agree (a x : ℝ) (ha : 0<a) (hx : 0<x) (hne : x≠a) :
    deriv (F a) x=deriv (f a) x := by
  rw [(F_deriv a x).deriv,(f_deriv a x (by positivity) (sub_ne_zero.mpr hne)).deriv]
  rw [sine_v_series]
  have H1 := tanh_tail x hx
  have H2 := coth_tail (x+a) (by positivity : x+a≠0)
  have H3 := coth_tail (x-a) (sub_ne_zero.mpr hne)
  unfold c
  rw [show Real.pi/2*(x+a)=Real.pi*(x+a)/2 by ring,show Real.pi/2*(x-a)=Real.pi*(x-a)/2 by ring]
  linear_combination -H1+H2+H3

theorem F_continuous (a : ℝ) : Continuous (F a) :=
  continuous_iff_continuousAt.mpr (fun x => (F_deriv a x).continuousAt)

theorem f_continuous (a : ℝ) : Continuous (f a) := by
  unfold f
  exact (hX_continuous a).log (fun x => (hX_pos a x).ne')

theorem f_limit (a : ℝ) : Tendsto (f a) atTop (𝓝 0) := by
  simpa [f,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp (hX_limit a)

theorem F_limit (a : ℝ) : Tendsto (F a) atTop (𝓝 0) := by
  let w : ℝ → ℂ := (Ioi (0:ℝ)).indicator (fun t => (HilbertStatement.v a t:ℂ))
  have hw : Integrable w := by
    unfold w
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact Complex.ofRealCLM.integrable_comp (HilbertStatement.v_integrable a)
  have H := (Real.zero_at_infty_fourierIntegral w).comp
    ((tendsto_id.atTop_div_const (show 0<2*Real.pi by positivity)).mono_right atTop_le_cocompact)
  have H' := (Complex.continuous_re.continuousAt (x:=0)).tendsto.comp H
  have HT := H'.const_mul (2:ℝ)
  simp only [Function.comp_def,Complex.zero_re,mul_zero] at HT
  apply HT.congr
  intro x
  have hE : (∫ t : ℝ, exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • w t).re =
      ∫ t in Ioi (0:ℝ), HilbertStatement.v a t*Real.cos (x*t) := by
    have hg : Integrable (fun t : ℝ => exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • w t) := by
      have hcont : Continuous (fun t : ℝ => exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I)) := by fun_prop
      apply Integrable.mono' hw.norm (hcont.aestronglyMeasurable.smul hw.aestronglyMeasurable)
      filter_upwards with t
      rw [smul_eq_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    have Hr := integral_re hg
    change (∫ t : ℝ, (exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • w t).re) = (∫ t : ℝ, exp (((-2*Real.pi*t*(x/(2*Real.pi)):ℝ):ℂ)*I) • w t).re at Hr
    rw [← Hr,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t∈Ioi (0:ℝ)
    · simp only [w,Set.indicator_of_mem ht,smul_eq_mul,Complex.mul_re,ofReal_re,ofReal_im,
        Complex.exp_ofReal_mul_I_re,mul_zero,sub_zero]
      rw [show -2*Real.pi*t*(x/(2*Real.pi))= -(x*t) by field_simp [Real.pi_ne_zero]<;> ring,Real.cos_neg]
      ring
    · simp [w,Set.indicator_of_notMem ht]
  simp only [id_eq]
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,hE]
  rfl

theorem F_even (a x : ℝ) : F a (-x)=F a x := by
  unfold F
  simp_rw [neg_mul,Real.cos_neg]

theorem sd_even (x : ℝ) : sd (-x)=sd x := by
  by_cases hx : x=0
  · simp [hx]
  · simp [sd,hx,neg_ne_zero.mpr hx,mul_neg,Real.sinh_neg]

theorem f_even (a x : ℝ) : f a (-x)=f a x := by
  unfold f hX
  rw [neg_sq,mul_neg,Real.cosh_neg,show -x+a= -(x-a) by ring,show -x-a= -(x+a) by ring,sd_even,sd_even]
  congr 1
  ring

theorem fourier_identity (a : ℝ) (ha : 0<a) (x : ℝ) : F a x=f a x := by
  have hdF : Differentiable ℝ (F a) := fun x => (F_deriv a x).differentiableAt
  have h_outer : DifferentiableOn ℝ (f a) (Ioi a) := by
    intro x hx
    have hx' : a<x := hx
    exact (f_deriv a x (by linarith : x+a≠0) (by linarith : x-a≠0)).differentiableAt.differentiableWithinAt
  have h_eq : EqOn (deriv (F a)) (deriv (f a)) (Ioi a) := by
    intro x hx
    have hx' : a<x := hx
    exact derivatives_agree a x ha (by linarith) (by linarith)
  obtain ⟨k,hk⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hdF.differentiableOn h_outer h_eq
  have hk0 : k=0 := by
    have H : Tendsto (fun x => f a x+k) atTop (𝓝 k) := by
      simpa using (f_limit a).add_const k
    have HH : Tendsto (F a) atTop (𝓝 k) := H.congr' (by
      filter_upwards [eventually_gt_atTop a] with y hy
      exact (hk hy).symm)
    exact (tendsto_nhds_unique (F_limit a) HH).symm
  have h_outer_eq : EqOn (F a) (f a) (Ioi a) := by simpa [hk0] using hk
  have h_outer_closed : EqOn (F a) (f a) (Ici a) := by
    have Hclosed := isClosed_eq (F_continuous a) (f_continuous a)
    have H := Hclosed.closure_subset_iff.mpr h_outer_eq
    rw [closure_Ioi] at H
    exact H
  have h_inner : DifferentiableOn ℝ (f a) (Ioo 0 a) := by
    intro y hy
    have hy1 := hy.1
    have hy2 := hy.2
    exact (f_deriv a y (by linarith : y+a≠0) (by linarith : y-a≠0)).differentiableAt.differentiableWithinAt
  have Hinner : EqOn (deriv (F a)) (deriv (f a)) (Ioo 0 a) := by
    intro y hy
    exact derivatives_agree a y ha hy.1 hy.2.ne
  obtain ⟨l,hl⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (convex_Ioo 0 a).isPreconnected hdF.differentiableOn h_inner Hinner
  have Hclosed := isClosed_eq (F_continuous a) ((f_continuous a).add continuous_const : Continuous (fun y => f a y+l))
  have H := Hclosed.closure_subset_iff.mpr hl
  rw [closure_Ioo ha.ne] at H
  have Ha := H (show a ∈ Icc 0 a from ⟨ha.le,le_rfl⟩)
  have houterA := h_outer_closed (show a ∈ Ici a from mem_Ici.mpr le_rfl)
  have hl0 : l=0 := by change F a a=f a a+l at Ha; linarith
  have Hpos (y : ℝ) (hy : 0≤y) : F a y=f a y := by
    by_cases hya : a≤y
    · exact h_outer_closed hya
    · have H' := H (show y ∈ Icc 0 a from ⟨hy,le_of_not_ge hya⟩)
      change F a y=f a y+l at H'
      simpa [hl0] using H'
  by_cases hx : 0≤x
  · exact Hpos x hx
  · rw [← F_even a x,← f_even a x]
    exact Hpos _ (by linarith)

#print axioms f_deriv
#print axioms derivatives_agree
#print axioms F_limit
#print axioms fourier_identity
end FourierIdentity
