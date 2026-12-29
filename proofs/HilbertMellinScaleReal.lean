import Mathlib
open Set Filter MeasureTheory
namespace HilbertMellinScaleReal
set_option maxHeartbeats 1000000

theorem integral_scale (f:ℝ→ℝ) (s r:ℝ) (hr:0<r):
    (∫ t in Ioi (0:ℝ), t^(s-1)*f (r*t))=r^(-s)*(∫ t in Ioi (0:ℝ),t^(s-1)*f t):=by
  calc
    _ = ∫ t in Ioi (0:ℝ),r^(-(s-1))*((r*t)^(s-1)*f (r*t)):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.mul_rpow hr.le ht.le]
      rw [show r^(-(s-1))*(r^(s-1)*t^(s-1)*f (r*t))=(r^(-(s-1))*r^(s-1))*(t^(s-1)*f (r*t)) by ring,
        ← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_mul]
    _ = r^(-s)*(∫ t in Ioi (0:ℝ),t^(s-1)*f t):=by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun t:ℝ=>t^(s-1)*f t) 0 hr,mul_zero,smul_eq_mul,←mul_assoc,
        ←Real.rpow_neg_one,←Real.rpow_add hr]
      congr 2 <;> ring

theorem integrable_scale (f:ℝ→ℝ) (s r:ℝ) (hr:0<r)
    (hf:IntegrableOn (fun t=>t^(s-1)*f t) (Ioi 0)):
    IntegrableOn (fun t=>t^(s-1)*f (r*t)) (Ioi 0):=by
  have H:= (integrableOn_Ioi_comp_mul_left_iff (fun t:ℝ=>t^(s-1)*f t) 0 hr).mpr (by simpa using hf)
  have H':IntegrableOn (fun t:ℝ=>r^(-(s-1))*((r*t)^(s-1)*f (r*t))) (Ioi 0):=H.const_mul _
  apply H'.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.mul_rpow hr.le ht.le]
  rw [show r^(-(s-1))*(r^(s-1)*t^(s-1)*f (r*t))=(r^(-(s-1))*r^(s-1))*(t^(s-1)*f (r*t)) by ring,
        ← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_mul]

#print axioms integral_scale
#print axioms integrable_scale
end HilbertMellinScaleReal
