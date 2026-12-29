import Hilbert18MinusLp
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Hilbert18MinusOffDiagonalMoment
open Hilbert18MinusKernel Hilbert18MinusIntegrable Hilbert18MinusLp
open Hilbert18MinusKernel
set_option maxHeartbeats 1000000

noncomputable def Qw (a:ℝ):ℝ:=(1/2)*(∫ t in Ioi (0:ℝ), t*(Hilbert18MinusKernel.w a t)^2)

theorem Qw_integrable (a:ℝ) (ha:0≤a) (ha1:True):
    IntegrableOn (fun t=>t*(Hilbert18MinusKernel.w a t)^2) (Ioi 0):=by
  obtain ⟨C,hC,HC⟩:=w_bdd a ha ha1
  have H:IntegrableOn (fun t=>Hilbert18MinusKernel.w a t*(t*Hilbert18MinusKernel.w a t)) (Ioi 0):=
    (tw_integrable a ha ha1).bdd_mul (w_measurable a).aestronglyMeasurable ⟨C,HC⟩
  apply H.congr
  filter_upwards with t
  ring

noncomputable def tri (a : ℝ) (p : ℝ×ℝ) : ℝ :=
  (Ico (-p.2) 0).indicator (fun _ => Hilbert18MinusKernel.w a p.2^2) p.1

theorem tri_measurable (a : ℝ) : Measurable (tri a) := by
  have H : tri a=({p : ℝ×ℝ | -p.2≤p.1 ∧ p.1<0}).indicator (fun p => Hilbert18MinusKernel.w a p.2^2) := by
    funext p
    simp [tri,Set.indicator_apply]
  rw [H]
  apply Measurable.indicator ((w_measurable a).comp measurable_snd |>.pow_const 2)
  exact (measurableSet_le (measurable_snd.neg) measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)

theorem tri_nonneg (a : ℝ) (p : ℝ×ℝ) : 0≤tri a p :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem tri_col (a w : ℝ) :
    (∫ t,tri a (t,w))= (Ioi (0:ℝ)).indicator (fun t => t*Hilbert18MinusKernel.w a t^2) w := by
  change (∫ t : ℝ,(Ico (-w) 0).indicator (fun _ => Hilbert18MinusKernel.w a w^2) t)=_
  rw [integral_indicator_const _ measurableSet_Ico,measureReal_def,Real.volume_Ico]
  simp only [zero_sub,neg_neg,ENNReal.toReal_ofReal',smul_eq_mul]
  by_cases h : 0<w
  · rw [max_eq_left h.le,Set.indicator_of_mem (show w∈Ioi (0:ℝ) from h)]
  · rw [max_eq_right (le_of_not_gt h),zero_mul,Set.indicator_of_notMem (show w∉Ioi (0:ℝ) from h)]

theorem tri_integrable (a : ℝ) (ha:0≤a) (ha1:True) : Integrable (tri a) (volume.prod volume) := by
  apply (integrable_prod_iff' (tri_measurable a).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with w
    change Integrable ((Ico (-w) 0).indicator (fun _ : ℝ => Hilbert18MinusKernel.w a w^2))
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp [Real.volume_Ico])
  · simp_rw [Real.norm_eq_abs,abs_of_nonneg (tri_nonneg a _),tri_col,integrable_indicator_iff measurableSet_Ioi]
    exact Qw_integrable a ha ha1

theorem tri_row (a t : ℝ) :
    (∫ w,tri a (t,w)) =
      (Iio (0:ℝ)).indicator (fun t => ∫ u in Ici (0:ℝ), Hilbert18MinusKernel.w a (t-u)^2) t := by
  by_cases ht : t<0
  · rw [Set.indicator_of_mem (show t∈Iio (0:ℝ) from ht),← integral_indicator measurableSet_Ici]
    have H (u : ℝ) : tri a (t,u-t)=
      (Ici (0:ℝ)).indicator (fun u => Hilbert18MinusKernel.w a (t-u)^2) u := by
      unfold tri
      by_cases hu : 0≤u
      · rw [Set.indicator_of_mem (show t∈Ico (-(u-t)) 0 from ⟨by linarith,ht⟩),
          Set.indicator_of_mem (show u∈Ici (0:ℝ) from hu),show u-t= -(t-u) by ring,w_even]
      · rw [Set.indicator_of_notMem (show t∉Ico (-(u-t)) 0 from fun h => hu (by linarith [h.1])),
          Set.indicator_of_notMem (show u∉Ici (0:ℝ) from hu)]
    rw [← integral_sub_right_eq_self (fun w => tri a (t,w)) t]
    simp_rw [H]
  · rw [Set.indicator_of_notMem (show t∉Iio (0:ℝ) from ht)]
    apply integral_eq_zero_of_ae
    filter_upwards with w
    simp [tri,Set.indicator_of_notMem (show t∉Ico (-w) 0 from fun h => ht h.2)]

theorem rowMoment_integrable (a : ℝ) (ha:0≤a) (ha1:True) :
    Integrable ((Iio (0:ℝ)).indicator (fun t => ∫ u in Ici (0:ℝ), Hilbert18MinusKernel.w a (t-u)^2)) := by
  have H := (tri_integrable a ha ha1).integral_prod_left
  simp_rw [tri_row] at H
  exact H

theorem rowMoment (a : ℝ) (ha:0≤a) (ha1:True) :
    (∫ t in Iio (0:ℝ),∫ u in Ici (0:ℝ), Hilbert18MinusKernel.w a (t-u)^2)=2*Qw a := by
  rw [← integral_indicator measurableSet_Iio]
  simp_rw [← tri_row]
  rw [← integral_prod _ (tri_integrable a ha ha1),integral_prod_symm _ (tri_integrable a ha ha1)]
  simp_rw [tri_col,integral_indicator measurableSet_Ioi,Qw]
  ring

#print axioms rowMoment_integrable
#print axioms rowMoment
end Hilbert18MinusOffDiagonalMoment
