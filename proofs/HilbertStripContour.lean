import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set Complex MeasureTheory
open scoped Topology Interval
namespace HilbertStripContour
set_option maxHeartbeats 1000000

noncomputable def point (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

@[simp] theorem at_re (x y : ℝ) : (point x y).re=x := by simp [point]
@[simp] theorem at_im (x y : ℝ) : (point x y).im=y := by simp [point]

theorem strip_line_integrable (f : ℂ→ℂ) (c M : ℝ)
    (hc : Continuous (fun x:ℝ=>f (point x c)))
    (H : ∀ x:ℝ, ‖f (point x c)‖≤M/(1+x^2)) :
    Integrable (fun x:ℝ=>f (point x c)) := by
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul M) hc.aestronglyMeasurable
  filter_upwards with x
  simpa [div_eq_mul_inv] using H x

theorem strip_rect (f : ℂ→ℂ) (h r : ℝ) (hh : 0≤h) (hr : 0≤r)
    (A : ∀ z:ℂ, 0≤z.im → z.im≤h → AnalyticAt ℂ f z) :
    (∫ x : ℝ in -r..r, f (point x 0)) - (∫ x : ℝ in -r..r, f (point x h)) +
    I*(∫ y : ℝ in 0..h, f (point r y)) - I*(∫ y : ℝ in 0..h, f (point (-r) y))=0 := by
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (point (-r) 0) (point r h)
  simp only [at_re,at_im] at H
  have HH := H (fun z hz=>by
    rw [mem_reProdIm,uIcc_of_le hh] at hz
    exact (A z hz.2.1 hz.2.2).differentiableAt.differentiableWithinAt)
  simpa [point,smul_eq_mul] using HH

theorem strip_vertical_tendsto (f : ℂ→ℂ) (h M : ℝ) (hh : 0≤h) (hM:0≤M)
    (sgn : ℝ) (hs : sgn^2=1)
    (H : ∀ z:ℂ, 0≤z.im→z.im≤h→‖f z‖≤M/(1+z.re^2)) :
    Tendsto (fun r:ℝ=>∫ y : ℝ in 0..h, f (point (sgn*r) y)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have HT : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ)≠0))
  have Hbound : Tendsto (fun r : ℝ => M/(1+r^2)*h) atTop (𝓝 0) := by
    have H1 := HT.inv_tendsto_atTop
    have H2 := ((tendsto_const_nhds (x:=M)).mul H1).mul (tendsto_const_nhds (x:=h))
    simpa [div_eq_mul_inv] using H2
  apply squeeze_zero (fun _=> norm_nonneg _) _ Hbound
  intro r
  have HT' : ∀ y∈uIoc 0 h, ‖f (point (sgn*r) y)‖≤M/(1+r^2) := by
    intro y hy
    rw [uIoc_of_le hh] at hy
    have J := H (point (sgn*r) y) (by simpa using hy.1.le) (by simpa using hy.2)
    simpa [mul_pow,hs] using J
  simpa [abs_of_nonneg hh] using intervalIntegral.norm_integral_le_of_norm_le_const HT'

theorem strip_shift (f : ℂ→ℂ) (h M : ℝ) (hh : 0≤h) (hM:0≤M)
    (A : ∀ z:ℂ, 0≤z.im → z.im≤h → AnalyticAt ℂ f z)
    (H : ∀ z:ℂ, 0≤z.im→z.im≤h→‖f z‖≤M/(1+z.re^2)) :
    (∫ x:ℝ,f (point x 0))=(∫ x:ℝ,f (point x h)) := by
  have Ic (y : ℝ) (hy : 0≤y) (hy' : y≤h) : Integrable (fun x:ℝ=>f (point x y)) := by
    apply strip_line_integrable f y M
    · apply continuous_iff_continuousAt.mpr
      intro x
      apply (A (point x y) (by simpa using hy) (by simpa using hy')).continuousAt.comp (f := fun x : ℝ => point x y)
      unfold point
      fun_prop
    · intro x
      simpa using H (point x y) (by simpa using hy) (by simpa using hy')
  have B0 := intervalIntegral_tendsto_integral (Ic 0 le_rfl hh) tendsto_neg_atTop_atBot tendsto_id
  have Bh := intervalIntegral_tendsto_integral (Ic h hh le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have Vp := strip_vertical_tendsto f h M hh hM 1 (by norm_num) H
  have Vm := strip_vertical_tendsto f h M hh hM (-1) (by norm_num) H
  simp only [one_mul] at Vp
  simp only [neg_mul,one_mul] at Vm
  have J := ((B0.sub Bh).add ((tendsto_const_nhds (x:=I)).mul Vp)).sub ((tendsto_const_nhds (x:=I)).mul Vm)
  simp only [mul_zero,add_zero,sub_zero] at J
  have J0 : Tendsto (fun r:ℝ=>(∫ x : ℝ in -r..r, f (point x 0)) - (∫ x : ℝ in -r..r, f (point x h)) +
    I*(∫ y : ℝ in 0..h, f (point r y)) - I*(∫ y : ℝ in 0..h, f (point (-r) y))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact (strip_rect f h r hh hr A).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique J J0)

#print axioms strip_rect
#print axioms strip_vertical_tendsto
#print axioms strip_shift
end HilbertStripContour
