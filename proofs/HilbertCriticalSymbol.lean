import ReferenceSymbolSmooth
open Filter Set
open scoped Topology
namespace HilbertCriticalSymbol
open ReferenceSymbolAnalytic ReferenceSymbolSmooth ReferenceFlatTail PositiveHilbertFactor GreenSmoothSymbol FourierIdentity
set_option maxHeartbeats 1000000

theorem HY_eq_pos (y:ℝ) (hy:0<y) : HY 0 y=hY 0 y := by
  have HH:=hY_identity 0 y hy.le
  unfold HY D
  rw [show (0:ℝ)^2=0 by norm_num,dslope_of_ne _ hy.ne',slope_def_field,C_eq y hy.le,C_eq 0 (by norm_num)]
  simp only [Real.sqrt_zero,mul_zero,Real.cosh_zero,sub_zero]
  have hc:Real.cosh (Real.pi*Real.sqrt y)≠0:=(Real.cosh_pos _).ne'
  field_simp [hc,show y+1/4≠0 by positivity,hy.ne'] at HH ⊢
  norm_num [Real.cosh_zero] at HH
  nlinarith only [HH]

theorem HY_eq_zero (y:ℝ) (hy:0≤y) : HY 0 y=hY 0 y := by
  rcases hy.eq_or_lt with h|h
  · subst y
    have H : Tendsto (HY 0) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (HY 0 0)) :=
      (HY_analytic 0 0 (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have H' : Tendsto (hY 0) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (hY 0 0)) :=
      (hY_continuous 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have HE : HY 0 =ᶠ[𝓝[Ioi (0:ℝ)] 0] hY 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact HY_eq_pos z hz
    exact tendsto_nhds_unique H (H'.congr' HE.symm)
  · exact HY_eq_pos y h

theorem U_analytic_zero (u : ℝ) (hu : 0<u) (hu4 : u≤4) : AnalyticAt ℝ (U 0) u := by
  have HYpos : 0<HY 0 (yOf u) := by
    rw [HY_eq_zero _ (yOf_nonneg u hu hu4)]
    exact hX_pos _ _
  have H := (HY_analytic 0 (yOf u) (yOf_nonneg u hu hu4)).comp (show AnalyticAt ℝ yOf u by
    unfold yOf
    exact (analyticAt_id.inv hu.ne').sub analyticAt_const)
  have HL := H.log HYpos
  apply HL.congr
  filter_upwards [Ioi_mem_nhds hu] with z hz
  simp only [U,if_neg (not_le_of_gt (show 0<z from hz)),Function.comp_apply]

theorem U_res_zero (x : ℝ) : U 0 (res x)=f 0 x := by
  unfold U
  rw [if_neg (not_le_of_gt (res_pos x))]
  have H : yOf (res x)=x^2 := by unfold yOf res; rw [inv_inv]; ring
  rw [H,HY_eq_zero _ (sq_nonneg x)]
  unfold hY
  rw [Real.sqrt_sq_eq_abs]
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
    rfl
  · rw [abs_of_neg (lt_of_not_ge hx)]
    exact f_even 0 x

theorem U_tail_zero (u : ℝ) (hu : 0<u) (hu1 : u<1)
    (hd : 1-((0:ℝ)^2+1/4)*u≠0) : U 0 u=tail 0 u := by
  unfold U tail
  rw [if_neg (not_le_of_gt hu),HY_eq_zero _ (yOf_nonneg u hu (by linarith)),sech_exp u hu]
  have HH := hY_identity 0 (yOf u) (yOf_nonneg u hu (by linarith))
  have E : 1/(yOf u+1/4)=u := by unfold yOf; rw [sub_add_cancel,one_div,inv_inv]
  rw [E] at HH
  apply congrArg Real.log
  rw [eq_div_iff hd]
  unfold z
  simpa only [div_eq_mul_inv] using HH

theorem U_smooth_zero : ContDiffOn ℝ 3 (U 0) (Icc 0 4) := by
  intro u hu
  have h0 : 0≤u := hu.1
  rcases eq_or_lt_of_le h0 with hu0|hu0
  · subst u
    apply (tail_smoothAt 0).contDiffWithinAt.congr_of_eventuallyEq
    · have Hden : ContinuousAt (fun u : ℝ => 1-((0:ℝ)^2+1/4)*u) 0 := by fun_prop
      have HH := Hden.eventually_ne (by norm_num : 1-((0:ℝ)^2+1/4)*0≠0)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
        HH.filter_mono nhdsWithin_le_nhds] with z hz hz1 hz2
      rcases eq_or_lt_of_le hz.1 with h | h
      · rw [← h,U_zero,tail_zero]
      · exact U_tail_zero z h hz1 hz2
    · rw [U_zero,tail_zero]
  · exact (U_analytic_zero u hu0 hu.2).contDiffAt.contDiffWithinAt


#print axioms HY_eq_pos
#print axioms HY_eq_zero
#print axioms U_analytic_zero
#print axioms U_res_zero
#print axioms U_tail_zero
#print axioms U_smooth_zero
end HilbertCriticalSymbol
