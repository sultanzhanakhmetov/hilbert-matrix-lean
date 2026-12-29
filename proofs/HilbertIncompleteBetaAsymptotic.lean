import HilbertIncompleteBeta

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertIncompleteBetaAsymptotic
open HilbertIncompleteBeta HilbertBetaMoments
set_option maxHeartbeats 1000000

theorem incBeta_tendsto (v d : ℂ) (hv : 0<v.re) (hd : 0<d.re) :
    Tendsto (incBeta v d) (𝓝[<] (1:ℝ)) (𝓝 (betaIntegral v d)) := by
  have H := intervalIntegral.continuousOn_primitive_interval' (betaIntegral_convergent hv hd) (a:= (0:ℝ)) left_mem_uIcc
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at H
  have HH := H 1 (by simp)
  change Tendsto (incBeta v d) (𝓝[Icc 0 1] 1) (𝓝 (betaIntegral v d)) at HH
  apply HH.mono_left
  rw [nhdsWithin]
  apply le_inf nhdsWithin_le_nhds
  rw [Filter.le_principal_iff]
  filter_upwards [self_mem_nhdsWithin, Filter.mem_of_superset (show Ioi 0 ∈ 𝓝[<] (1:ℝ) from nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) (Subset.rfl)] with x hx h0
  exact ⟨h0.le,hx.le⟩

theorem beta_shift_imaginary (v d : ℂ) (hv : 0<v.re) (hd : d.re=0) (hd0 : d≠0) :
    ((v+d)/d)*betaIntegral v (d+1)=Gamma v*Gamma d/Gamma (v+d) := by
  have hd1 : 0<(d+1).re := by simp [hd]
  have hvd : 0<(v+d).re := by simp [hd,hv]
  have hvd0 : v+d≠0 := by intro H; rw [H,zero_re] at hvd; exact lt_irrefl _ hvd
  rw [betaIntegral_eq_Gamma_mul_div _ _ hv hd1, Gamma_add_one _ hd0, ← add_assoc, Gamma_add_one _ hvd0]
  field_simp [hd0,hvd0,Gamma_ne_zero_of_re_pos hvd]

/-- An explicit regularized incomplete beta limit at the boundary Re d=0.
The oscillating boundary term is kept exactly, rather than converged separately. -/
theorem incBeta_regularized_limit (v d : ℂ) (hv : 0<v.re) (hd : d.re=0) (hd0 : d≠0) :
    Tendsto (fun T : ℝ => incBeta v d T+primitive v d T/d) (𝓝[<] (1:ℝ))
      (𝓝 (Gamma v*Gamma d/Gamma (v+d))) := by
  have hd1 : 0<(d+1).re := by simp [hd]
  have H := (incBeta_tendsto v (d+1) hv hd1).const_mul ((v+d)/d)
  rw [beta_shift_imaginary v d hv hd hd0] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin, Filter.mem_of_superset (show Ioi 0 ∈ 𝓝[<] (1:ℝ) from nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))) (Subset.rfl)] with T hT1 hT0
  have E := incBeta_recurrence v d hv T hT0.le hT1
  field_simp [hd0]
  linear_combination -E

#print axioms incBeta_tendsto
#print axioms beta_shift_imaginary
#print axioms incBeta_regularized_limit
end HilbertIncompleteBetaAsymptotic
