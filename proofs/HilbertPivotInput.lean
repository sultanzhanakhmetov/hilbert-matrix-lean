import HilbertKernelCellBounds
import HilbertLemma51Threshold
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotInput
open HilbertKernelRegularity HilbertKernelCellBounds
set_option maxHeartbeats 1000000

theorem shifted_family (a η:ℝ) (hη:0<η) (hη':η<1/2) :
    ∃ D>0,∀ d≥0,
      let u:=fun t=>plus a (t+d)
      let u1:=fun t=>deriv (plus a) (t+d)
      let u2:=fun t=>deriv (deriv (plus a)) (t+d)
      (∀ t≥0,|u t|≤D*Real.exp (-η*t) ∧ |u1 t|≤D*Real.exp (-η*t) ∧ |u2 t|≤D*Real.exp (-η*t)) ∧
      (∀ t≥0,HasDerivWithinAt u (u1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt u1 (u2 t) (Ici 0) t) := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds a η hη hη'
  refine ⟨D,hD,?_⟩
  intro d hd
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have H:=HD (t+d) (by linarith)
    have E : D*Real.exp (-η*(t+d))≤D*Real.exp (-η*t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD.le
    exact ⟨H.1.trans E,H.2.1.trans E,H.2.2.trans E⟩
  · intro t ht
    have H : HasDerivAt (plus a) (deriv (plus a) (t+d)) (t+d) :=
      ((plus_smooth a 2).differentiable (by norm_num) (t+d)).hasDerivAt
    have Ht : HasDerivAt (fun x:ℝ=>x+d) 1 t := (hasDerivAt_id t).add_const d
    simpa only [Function.comp_def,mul_one] using (H.comp t Ht).hasDerivWithinAt (s:=Ici 0)
  · intro t ht
    have H : HasDerivAt (deriv (plus a)) (deriv (deriv (plus a)) (t+d)) (t+d) :=
      ((plus_smooth a 2).differentiable_deriv_two (t+d)).hasDerivAt
    have Ht : HasDerivAt (fun x:ℝ=>x+d) 1 t := (hasDerivAt_id t).add_const d
    simpa only [Function.comp_def,mul_one] using (H.comp t Ht).hasDerivWithinAt (s:=Ici 0)

#print axioms shifted_family
end HilbertPivotInput
