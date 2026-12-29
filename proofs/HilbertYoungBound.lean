import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.L2Space
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace Convolution
namespace HilbertYoungBound
set_option maxHeartbeats 1000000

noncomputable def conv (p x : ℝ→ℝ) (t : ℝ) := ∫ u:ℝ,p u*x (t-u)

theorem row_cauchy (p x : ℝ→ℝ) (hp : Integrable p) (h0 : ∀ u,0≤p u)
    (B : ℝ) (hB : 0≤B) (hb : ∀ u,p u≤B) (hx : MemLp x 2 volume) (t : ℝ) :
    (∫ u:ℝ,p u*|x (t-u)|)^2 ≤ (∫ u:ℝ,p u)*(∫ u:ℝ,p u*(x (t-u))^2) := by
  let f:=fun u:ℝ=>Real.sqrt (p u)
  let g:=fun u:ℝ=>Real.sqrt (p u)*|x (t-u)|
  have hfm : AEStronglyMeasurable f volume := Real.continuous_sqrt.comp_aestronglyMeasurable hp.aestronglyMeasurable
  have hxt := hx.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume t)
  have hgm : AEStronglyMeasurable g volume := hfm.mul hxt.norm
  have Hf2 : (fun u=>f u^2)=p := funext fun u=>Real.sq_sqrt (h0 u)
  have Hg2 : (fun u=>g u^2)=fun u=>p u*(x (t-u))^2 := by
    funext u
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (h0 u),sq_abs]
  have hf : MemLp f 2 volume := by rw [memLp_two_iff_integrable_sq hfm,Hf2];exact hp
  have hg : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hgm,Hg2]
    apply ((hx.integrable_sq.comp_sub_left t).const_mul B).mono'
      (hp.aestronglyMeasurable.mul (hxt.aemeasurable.pow_const 2).aestronglyMeasurable)
    filter_upwards with u
    change ‖p u*(x (t-u))^2‖≤B*(x (t-u))^2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h0 u) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hb u) (sq_nonneg _)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff])
    (f:=f) (g:=g) (ae_of_all _ (fun u=>Real.sqrt_nonneg _))
    (ae_of_all _ (fun u=>by dsimp [g];positivity)) (by simpa using hf) (by simpa using hg)
  have E : (fun u=>f u*g u)=fun u=>p u*|x (t-u)| := by
    funext u
    dsimp [f,g]
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (h0 u)]
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at H
  rw [show (fun u=>f u*g u)=_ from E,Hf2,Hg2] at H
  have Hnon : 0≤∫ u:ℝ,p u*|x (t-u)| := integral_nonneg (fun u=>mul_nonneg (h0 u) (by positivity))
  have HH := pow_le_pow_left₀ Hnon H 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg h0),Real.sq_sqrt (integral_nonneg (fun u=>mul_nonneg (h0 u) (by positivity)))] at HH
  exact HH

/-- Young/Schur bound for a nonnegative convolution majorant.
The operator output may be any already measured L² function dominated by it. -/
theorem dominated_L2 (p x y : ℝ→ℝ) (hp : Integrable p) (h0 : ∀ u,0≤p u)
    (B : ℝ) (hB : 0≤B) (hb : ∀ u,p u≤B) (hx : MemLp x 2 volume) (hy : MemLp y 2 volume)
    (H : ∀ᵐ t ∂volume, |y t|≤conv p (fun u=>|x u|) t) :
    (∫ t:ℝ,(y t)^2)≤(∫ u:ℝ,p u)^2*(∫ t:ℝ,(x t)^2) := by
  let g:=fun t:ℝ=>∫ u:ℝ,p u*(x (t-u))^2
  have HC : Integrable g := hp.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hx.integrable_sq
  have HE : (∫ t:ℝ,g t)=(∫ u:ℝ,p u)*(∫ t:ℝ,(x t)^2) :=
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hp hx.integrable_sq
  have Hpoint : ∀ᵐ t ∂volume,(y t)^2≤(∫ u:ℝ,p u)*g t := by
    filter_upwards [H] with t ht
    have HH := pow_le_pow_left₀ (abs_nonneg (y t)) ht 2
    rw [sq_abs] at HH
    exact HH.trans (row_cauchy p x hp h0 B hB hb hx t)
  have HI := integral_mono_ae hy.integrable_sq (HC.const_mul (∫ u:ℝ,p u)) Hpoint
  rw [integral_const_mul,HE] at HI
  exact HI.trans_eq (by ring)

#print axioms row_cauchy
#print axioms dominated_L2
end HilbertYoungBound
