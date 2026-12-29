import HilbertContinuationCoefficient
open Complex Set Filter
open scoped Topology
namespace HilbertContinuationPole
open HilbertContinuationCoefficient
set_option maxHeartbeats 1500000

theorem zero_in_Dom:(0:ℂ)∈Dom:=by simpa using segment_in_Dom 0 le_rfl (by norm_num)

theorem Cext_analytic_off_zero (α:ℝ) (hα:1/2≤α) (w:ℂ) (hw:w∈Dom) (hn:w≠0):
    AnalyticAt ℂ (Cext α) w:=(Creg_analytic α hα w hw).div analyticAt_id hn

theorem Creg_zero_half:Creg (1/2) 0=0:=by
  unfold Creg
  norm_num [Complex.Gamma_zero]

theorem pole_residue (α:ℝ) (hα:1/2<α):
    Tendsto (fun w:ℂ=>w*Cext α w) (𝓝[≠] 0) (𝓝 (Creg α 0)) ∧ Creg α 0≠0:=by
  refine ⟨?_,Creg_zero_b_pos α hα⟩
  have H:ContinuousAt (Creg α) 0:=(Creg_analytic α hα.le 0 zero_in_Dom).continuousAt
  apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hn:w≠0:=hw
  unfold Cext
  field_simp [hn]

theorem removable_half:
    ∃ f:ℂ→ℂ, AnalyticAt ℂ f 0 ∧ ∀ w≠0, f w=Cext (1/2) w:=by
  refine ⟨dslope (Creg (1/2)) 0,?_,?_⟩
  · obtain ⟨p,hp⟩:=Creg_analytic (1/2) le_rfl 0 zero_in_Dom
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · intro w hw
    rw [dslope_of_ne _ hw,slope_def_field,sub_zero,Creg_zero_half,sub_zero]
    rfl

#print axioms zero_in_Dom
#print axioms Cext_analytic_off_zero
#print axioms Creg_zero_half
#print axioms pole_residue
#print axioms removable_half
end HilbertContinuationPole
