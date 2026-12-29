import HilbertRegularBetaIdentity

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRegularBetaDCT
open HilbertRegularBetaBound HilbertRegularBetaIdentity HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def regKernel (u d : ℂ) (r : ℝ) : ℂ :=
  R u d r+betaWeight (d+1) u r

noncomputable def damping (s : ℂ) (ε r : ℝ) : ℂ :=
  ((r/(ε+(1-ε)*r):ℝ):ℂ)^s

theorem regKernel_eq (u d : ℂ) (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    regKernel u d r=(r:ℂ)^(d-1)*((1-(r:ℂ))^(u-1)-1) := by
  have hx : (r:ℂ)≠0 := ofReal_ne_zero.mpr hr.1.ne'
  have hy : 1-(r:ℂ)≠0 := by rw [← ofReal_one,← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith [hr.2])
  have E1 : (r:ℂ)^d=(r:ℂ)^(d-1)*(r:ℂ) := by
    calc _ = (r:ℂ)^(d-1)*(r:ℂ)^(1:ℂ) := by rw [← cpow_add _ _ hx,sub_add_cancel]
         _ = _ := by rw [cpow_one]
  have E2 : (1-(r:ℂ))^u=(1-(r:ℂ))^(u-1)*(1-(r:ℂ)) := by
    calc _ = (1-(r:ℂ))^(u-1)*(1-(r:ℂ))^(1:ℂ) := by rw [← cpow_add _ _ hy,sub_add_cancel]
         _ = _ := by rw [cpow_one]
  rw [regKernel,R_eq u d r hr.1]
  unfold betaWeight
  rw [add_sub_cancel_right,E1,E2]
  ring

theorem regKernel_integrable (u d : ℂ) (hu : 0<u.re) (hd : d.re=0) :
    IntegrableOn (regKernel u d) (Ioo 0 1) :=
  (R_integrable u d hu hd).add (betaWeight_integrable _ _ (by simp [hd]) hu)

theorem damping_bound (s : ℂ) (hs : 0≤s.re) (ε r : ℝ) (hε : 0<ε) (hr : r∈Ioo (0:ℝ) 1) :
    ‖damping s ε r‖≤1 := by
  have he : r≤ε+(1-ε)*r := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hr.2.le)]
  have hden : 0<ε+(1-ε)*r := hr.1.trans_le he
  have hp : 0<r/(ε+(1-ε)*r) := div_pos hr.1 hden
  rw [damping,norm_cpow_eq_rpow_re_of_pos hp]
  exact Real.rpow_le_one hp.le ((div_le_one hden).2 he) hs

theorem damping_limit (s : ℂ) (r : ℝ) (hr : 0<r) :
    Tendsto (fun ε => damping s ε r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have HC : ContinuousAt (fun ε : ℝ => (r/(ε+(1-ε)*r):ℝ)) 0 := by
    apply continuousAt_const.div (by fun_prop)
    simpa using hr.ne'
  have HP : ContinuousAt (fun ε : ℝ => ((r/(ε+(1-ε)*r):ℝ):ℂ)) 0 :=
    continuous_ofReal.continuousAt.comp HC
  have H := HP.cpow (show ContinuousAt (fun _ : ℝ => s) 0 from continuousAt_const) (by simp [hr.ne',one_mem_slitPlane])
  have H' := H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa [damping,hr.ne'] using H'

theorem regKernel_limit (u d s : ℂ) (hu : 0<u.re) (hd : d.re=0) (hs : 0≤s.re) :
    Tendsto (fun ε => ∫ r in Ioo (0:ℝ) 1,regKernel u d r*damping s ε r)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ r in Ioo (0:ℝ) 1,regKernel u d r)) := by
  have hI := regKernel_integrable u d hu hd
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖regKernel u d r‖)
  · exact Filter.Eventually.of_forall (fun ε => hI.aestronglyMeasurable.mul
      ((by unfold damping; fun_prop : Measurable (damping s ε)).aestronglyMeasurable))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (damping_bound s hs ε r hε hr)
  · exact hI.norm
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
    simpa only [mul_one] using (damping_limit s r hr.1).const_mul (regKernel u d r)

#print axioms regKernel_eq
#print axioms regKernel_integrable
#print axioms damping_bound
#print axioms damping_limit
#print axioms regKernel_limit
end HilbertRegularBetaDCT
