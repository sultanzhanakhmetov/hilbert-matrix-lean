import HilbertPivotInput
import Mathlib.MeasureTheory.Integral.Prod
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertOddKernel
set_option maxHeartbeats 1000000

theorem odd_pair (K p:ℝ→ℝ) (M:ℝ) (hM:0≤M)
    (hK:Measurable K) (hodd:∀ t,K (-t)= -K t) (HB:∀ t,|K t|≤M)
    (hp:Measurable p) (hpi:IntegrableOn p (Ici 0)) :
    (∫ t in Ici (0:ℝ), (∫ u in Ici (0:ℝ),K (t-u)*p u)*p t)=0 := by
  let μ:=volume.restrict (Ici (0:ℝ))
  let f:=fun (t u:ℝ)=>K (t-u)*p u*p t
  have hpm : Integrable p μ:=hpi
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hprod : Integrable (fun x:ℝ×ℝ=>|p x.1| * |p x.2|) (μ.prod μ) :=
      hpm.abs.mul_prod hpm.abs
    apply (hprod.const_mul M).mono'
    · exact ((hK.comp (measurable_fst.sub measurable_snd)).mul (hp.comp measurable_snd) |>.mul (hp.comp measurable_fst)).aestronglyMeasurable
    · filter_upwards with x
      change ‖K (x.1-x.2)*p x.2*p x.1‖≤M*(|p x.1| * |p x.2|)
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      calc
        _ ≤ M* |p x.2| * |p x.1|:=by gcongr;exact HB _
        _ = _:=by ring
  have H:=integral_integral_swap hf
  have E (t u:ℝ) : f u t= -f t u := by
    unfold f
    rw [show u-t= -(t-u) by ring,hodd]
    ring
  have HH : (∫ t,∫ u,f t u ∂μ ∂μ)= -(∫ t,∫ u,f t u ∂μ ∂μ) := by
    calc
      _ = (∫ t,∫ u,f u t ∂μ ∂μ) := H
      _ = (∫ t,∫ u,-f t u ∂μ ∂μ) := by
        apply integral_congr_ae
        filter_upwards with t
        apply integral_congr_ae
        filter_upwards with u
        exact E t u
      _ = _ := by simp only [integral_neg]
  have H0 : (∫ t,∫ u,f t u ∂μ ∂μ)=0 := by linarith
  have HE : (∫ t in Ici (0:ℝ), (∫ u in Ici (0:ℝ),K (t-u)*p u)*p t)=(∫ t,∫ u,f t u ∂μ ∂μ) := by
    apply integral_congr_ae
    filter_upwards with t
    simp only [f,integral_mul_const]
    rfl
  rw [HE,H0]

#print axioms odd_pair
end HilbertOddKernel
