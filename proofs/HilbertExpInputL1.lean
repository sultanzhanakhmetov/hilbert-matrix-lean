import HilbertKWSymmetricBounds
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertExpInputL1
open HilbertKWSymmetricBounds
set_option maxHeartbeats 1000000

theorem exp_abs_memLp (δ : ℝ) (hδ : 0<δ) : MemLp (fun t:ℝ=>Real.exp (-δ*|t|)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous (fun t:ℝ=>Real.exp (-δ*|t|))).aestronglyMeasurable]
  convert LogFourierKernel.exp_abs_integrable (2*δ) (by positivity) using 1
  funext t
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem weighted_input_integrable (z : ℝ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (HZ : MemLp (fun t=>Real.exp (δ*|t|)*z t) 2 volume) : Integrable z := by
  have H := memLp_one_iff_integrable.mp ((exp_abs_memLp δ hδ).mul' HZ (r:=1))
  convert H using 1
  funext t
  rw [show Real.exp (δ*|t|)*z t*Real.exp (-δ*|t|)=(Real.exp (δ*|t|)*Real.exp (-δ*|t|))*z t by ring,← Real.exp_add,show δ*|t|+ -δ*|t|=0 by ring,Real.exp_zero,one_mul]

theorem weighted_halfline_input (z : ℝ→ℝ) (δ : ℝ) (hδ : 0<δ)
    (HZ : MemLp (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume) :
    MemLp (fun t=>Real.exp (δ*|t|)*(Ici (0:ℝ)).indicator z t) 2 volume ∧
      Integrable ((Ici (0:ℝ)).indicator z) := by
  have H:=HZ.indicator (measurableSet_Ici (a:=(0:ℝ)))
  have E : (Ici (0:ℝ)).indicator (fun t=>Real.exp (δ*max 0 t)*z t)=
      fun t=>Real.exp (δ*|t|)*(Ici (0:ℝ)).indicator z t := by
    funext t
    by_cases h:t∈Ici (0:ℝ)
    · have ht : 0≤t := h
      simp [Set.indicator_of_mem h,abs_of_nonneg ht,max_eq_right ht]
    · simp [Set.indicator_of_notMem h]
  rw [E] at H
  exact ⟨H,weighted_input_integrable _ δ hδ H⟩

#print axioms exp_abs_memLp
#print axioms weighted_halfline_input
end HilbertExpInputL1
