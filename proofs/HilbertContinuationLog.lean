import Mathlib
import HilbertBelowSymbolDerivative
open Complex Set Filter
open scoped Topology
namespace HilbertContinuationLog
set_option maxHeartbeats 1500000

noncomputable def sn (w:ℂ):ℂ:=Complex.sin ((Real.pi/2:ℝ)*w)
noncomputable def S (w:ℂ):ℂ:=dslope sn 0 w
noncomputable def H0 (w:ℂ):ℂ:=S w^2/2
noncomputable def U : Set ℂ:={w:ℂ | ‖w‖<1 ∧ 0<(H0 w).re}

theorem sn_analytic (w:ℂ):AnalyticAt ℂ sn w:=by
  unfold sn
  fun_prop

theorem S_analytic (w:ℂ):AnalyticAt ℂ S w:=by
  by_cases hw:w=0
  · subst w
    obtain ⟨p,hp⟩:=sn_analytic 0
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H:AnalyticAt ℂ (fun w=>sn w/w) w:=(sn_analytic w).div analyticAt_id hw
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    simp [S,dslope_of_ne _ hz,slope_def_field,sn]

theorem S_zero:S 0=(Real.pi/2:ℝ):=by
  have H:HasDerivAt sn ((Real.pi/2:ℝ):ℂ) 0:=by
    unfold sn
    have HL:HasDerivAt (fun w:ℂ=>((Real.pi/2:ℝ):ℂ)*w) ((Real.pi/2:ℝ):ℂ) 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).const_mul ((Real.pi/2:ℝ):ℂ)
    have HS:HasDerivAt Complex.sin 1 ((fun w:ℂ=>((Real.pi/2:ℝ):ℂ)*w) 0):=by simpa using Complex.hasDerivAt_sin (0:ℂ)
    simpa [Function.comp_def] using HS.comp 0 HL
  rw [S,dslope_same,H.deriv]

theorem H0_analytic (w:ℂ):AnalyticAt ℂ H0 w:=by unfold H0;exact ((S_analytic w).pow 2).div analyticAt_const (by norm_num)

theorem H0_zero:H0 0=(Real.pi^2/8:ℝ):=by
  unfold H0;rw [S_zero];push_cast;ring

theorem H0_eq (w:ℂ) (hw:w≠0):H0 w=(1-Complex.cos ((Real.pi:ℂ)*w))/(4*w^2):=by
  unfold H0 S
  rw [dslope_of_ne _ hw,slope_def_field,sub_zero]
  have H:sn 0=0:=by simp [sn]
  rw [H,sub_zero]
  unfold sn
  have E:Complex.cos ((Real.pi:ℂ)*w)=1-2*Complex.sin (((Real.pi/2:ℝ):ℂ)*w)^2:=by
    rw [show ((Real.pi:ℂ)*w)=2*(((Real.pi/2:ℝ):ℂ)*w) by push_cast;ring,Complex.cos_two_mul]
    linear_combination 2*Complex.sin_sq_add_cos_sq (((Real.pi/2:ℝ):ℂ)*w)
  rw [E]
  field_simp [hw];ring

theorem U_open : IsOpen U:=by
  unfold U
  have Hc:Continuous H0:=continuous_iff_continuousAt.mpr (fun w=>(H0_analytic w).continuousAt)
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const (Complex.continuous_re.comp Hc))

theorem segment_in_U (d:ℝ) (hd:0≤d) (hd1:d<1): (d:ℂ)∈U:=by
  constructor
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd];exact hd1
  · by_cases h:d=0
    · subst d
      rw [Complex.ofReal_zero,H0_zero,Complex.ofReal_re]
      positivity
    · rw [H0_eq (d:ℂ) (Complex.ofReal_ne_zero.mpr h)]
      have E:(1-Complex.cos ((Real.pi:ℂ)*(d:ℂ)))/(4*(d:ℂ)^2)=((1-Real.cos (Real.pi*d))/(4*d^2):ℝ):=by push_cast;rfl
      rw [E,Complex.ofReal_re]
      have Hpos:0<Real.pi*d:=mul_pos Real.pi_pos (lt_of_le_of_ne hd (Ne.symm h))
      have Hlt:Real.pi*d<2*Real.pi:=by nlinarith [Real.pi_pos]
      have Hc:Real.cos (Real.pi*d)<1:=HilbertBelowSymbolDerivative.cos_pi_lt_one d (lt_of_le_of_ne hd (Ne.symm h)) hd1
      exact div_pos (sub_pos.mpr Hc) (by positivity)

theorem log_analytic (w:ℂ) (hw:w∈U):AnalyticAt ℂ (fun z=>Complex.log (H0 z)) w:=by
  have hp:0<(H0 w).re:=hw.2
  exact (H0_analytic w).clog (Complex.mem_slitPlane_iff.mpr (Or.inl hp))

#print axioms sn_analytic
#print axioms S_analytic
#print axioms S_zero
#print axioms H0_analytic
#print axioms H0_zero
#print axioms H0_eq
#print axioms U_open
#print axioms segment_in_U
#print axioms log_analytic
end HilbertContinuationLog
