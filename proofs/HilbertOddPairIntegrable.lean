import HilbertOddKernel
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertOddPairIntegrable
set_option maxHeartbeats 1000000

theorem pair_integrable (K p:ℝ→ℝ) (M:ℝ) (hM:0≤M) (hK:Measurable K)
    (HB:∀ t,|K t|≤M) (hp:Measurable p) (hpi:IntegrableOn p (Ici 0)) :
    IntegrableOn (fun t=> (∫ u in Ici (0:ℝ),K (t-u)*p u)*p t) (Ici 0) := by
  let μ:=volume.restrict (Ici (0:ℝ))
  let f:=fun (t u:ℝ)=>K (t-u)*p u*p t
  have hpm : Integrable p μ:=hpi
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hprod : Integrable (fun x:ℝ×ℝ=>|p x.1| * |p x.2|) (μ.prod μ) := hpm.abs.mul_prod hpm.abs
    apply (hprod.const_mul M).mono'
    · exact ((hK.comp (measurable_fst.sub measurable_snd)).mul (hp.comp measurable_snd) |>.mul (hp.comp measurable_fst)).aestronglyMeasurable
    · filter_upwards with x
      change ‖K (x.1-x.2)*p x.2*p x.1‖≤M*(|p x.1| * |p x.2|)
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      calc
        _ ≤ M*|p x.2| * |p x.1|:=by gcongr;exact HB _
        _ = _:=by ring
  have H := hf.integral_prod_left
  change Integrable (fun t=>∫ u,f t u ∂μ) μ at H
  simpa only [f,integral_mul_const] using H

#print axioms pair_integrable
end HilbertOddPairIntegrable
