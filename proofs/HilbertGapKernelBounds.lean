import HilbertGapKernel
open Set Filter MeasureTheory Asymptotics Complex
open scoped Topology
namespace HilbertGapKernelBounds
open HilbertGapKernel
set_option maxHeartbeats 1500000

noncomputable def D (t:ℝ):ℝ:=
  q t*(1-q t)/(1+q t)^3+2*q t^2*(1-q t^2)/(1+q t^2)^3+q t*(1-q t^2)/(1+q t^2)^2

theorem D_deriv (t:ℝ):HasDerivAt V (D t) t:=V_deriv t

theorem q_bounds (t:ℝ) (ht:0≤t):0<q t ∧ q t≤1 ∧ 0≤1-q t ∧ 1-q t≤t ∧ 0≤1-q t^2 ∧ 1-q t^2≤2*t:=by
  have Hq:0<q t:=Real.exp_pos _
  have Hq1:q t≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have Ht:=Real.add_one_le_exp (-t)
  have Ht2:=Real.add_one_le_exp (-2*t)
  have E:q t^2=Real.exp (-2*t):=by unfold q;rw [← Real.exp_nat_mul];congr 1;norm_num
  change -t+1≤q t at Ht
  rw [← E] at Ht2
  refine ⟨Hq,Hq1,by linarith,by linarith,?_,by linarith⟩
  nlinarith [mul_nonneg Hq.le (sub_nonneg.mpr Hq1)]

theorem D_nonneg (t:ℝ) (ht:0≤t):0≤D t:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=q_bounds t ht
  unfold D
  positivity

theorem D_le_near (t:ℝ) (ht:0≤t):D t≤7*t:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=q_bounds t ht
  have hsq:q t^2≤1:=by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)]
  have hd1:1≤(1+q t)^3:=by nlinarith [sq_nonneg (q t),pow_nonneg h0.le 3]
  have hd2:1≤(1+q t^2)^3:=by nlinarith [sq_nonneg (q t^2),pow_nonneg (sq_nonneg (q t)) 3]
  have hd3:1≤(1+q t^2)^2:=by nlinarith [sq_nonneg (q t^2)]
  have A:q t*(1-q t)/(1+q t)^3≤t:=by
    refine (div_le_self (by positivity) hd1).trans ?_
    calc
      _ ≤ 1*(1-q t):=mul_le_mul_of_nonneg_right h1 h2
      _ ≤ t:=by simpa using h3
  have B:2*q t^2*(1-q t^2)/(1+q t^2)^3≤4*t:=by
    refine (div_le_self (by positivity) hd2).trans ?_
    have H:=mul_le_mul_of_nonneg_right hsq h4
    nlinarith only [H,h5]
  have C:q t*(1-q t^2)/(1+q t^2)^2≤2*t:=by
    refine (div_le_self (by positivity) hd3).trans ?_
    calc
      _ ≤ 1*(1-q t^2):=mul_le_mul_of_nonneg_right h1 h4
      _ ≤ 2*t:=by simpa using h5
  unfold D
  linarith

theorem D_le_top (t:ℝ) (ht:0≤t):D t≤4*q t:=by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=q_bounds t ht
  have hsq:q t^2≤q t:=by nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h1)]
  have hd1:1≤(1+q t)^3:=by nlinarith [sq_nonneg (q t),pow_nonneg h0.le 3]
  have hd2:1≤(1+q t^2)^3:=by nlinarith [sq_nonneg (q t^2),pow_nonneg (sq_nonneg (q t)) 3]
  have hd3:1≤(1+q t^2)^2:=by nlinarith [sq_nonneg (q t^2)]
  have A:q t*(1-q t)/(1+q t)^3≤q t:=by
    refine (div_le_self (by positivity) hd1).trans ?_
    nlinarith [sq_nonneg (q t)]
  have B:2*q t^2*(1-q t^2)/(1+q t^2)^3≤2*q t:=by
    refine (div_le_self (by positivity) hd2).trans ?_
    have H:=mul_le_mul_of_nonneg_left (show 1-q t^2≤1 by nlinarith [sq_nonneg (q t)]) (show 0≤2*q t^2 by positivity)
    nlinarith only [H,hsq]
  have C:q t*(1-q t^2)/(1+q t^2)^2≤q t:=by
    refine (div_le_self (by positivity) hd3).trans ?_
    nlinarith [mul_nonneg h0.le (sq_nonneg (q t))]
  unfold D
  linarith

theorem D_meas : Measurable D:=by unfold D q;fun_prop

theorem D_integrable : IntegrableOn D (Ioi 0):=by
  have HI:IntegrableOn (fun t:ℝ=>4*Real.exp (-t)) (Ioi 0):=
    (integrableOn_exp_mul_Ioi (by norm_num:(-1:ℝ)<0) 0).const_mul 4 |>.congr (by simp)
  apply HI.mono' D_meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (D_nonneg t ht.le)]
  exact D_le_top t ht.le

#print axioms D_deriv
#print axioms q_bounds
#print axioms D_nonneg
#print axioms D_le_near
#print axioms D_le_top
#print axioms D_meas
#print axioms D_integrable
end HilbertGapKernelBounds
