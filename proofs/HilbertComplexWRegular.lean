import HilbertWFlat
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open Filter Set Complex
open scoped Topology
namespace HilbertComplexWRegular
open HilbertWFlat
set_option maxHeartbeats 1000000

noncomputable def sc (z : ℂ) : ℂ := Complex.sinh ((Real.pi:ℂ)/2*z)
noncomputable def sdC (z : ℂ) : ℂ := dslope sc 0 z

theorem sc_analytic (z : ℂ) : AnalyticAt ℂ sc z := by
  unfold sc
  exact Complex.analyticAt_sinh.comp (f:=fun w : ℂ=>(Real.pi:ℂ)/2*w) (x:=z) (by fun_prop)

theorem sdC_analytic (z : ℂ) : AnalyticAt ℂ sdC z := by
  by_cases h : z=0
  · subst z
    obtain ⟨p,hp⟩ := sc_analytic 0
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have HH : AnalyticAt ℂ (fun z => (sc z-sc 0)/(z-0)) z :=
      ((sc_analytic z).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)
    apply HH.congr
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    rw [sdC,dslope_of_ne _ hw,slope_def_field]

theorem sc_zero : sc 0=0 := by simp [sc]

theorem sdC_zero : sdC 0=(Real.pi:ℂ)/2 := by
  rw [sdC,dslope_same]
  have H := (Complex.hasDerivAt_sinh ((Real.pi:ℂ)/2*0)).comp 0
    ((hasDerivAt_id (0:ℂ)).const_mul ((Real.pi:ℂ)/2))
  simpa [sc] using H.deriv

theorem sdC_mul (z : ℂ) : sdC z*z=sc z := by
  by_cases h : z=0
  · subst z; simp [sc_zero]
  · rw [sdC,dslope_of_ne _ h,slope_def_field,sc_zero,sub_zero,sub_zero,div_mul_cancel₀ _ h]

theorem sc_ne_zero {z : ℂ} (hz : z≠0) (hs : |z.im|<2) : sc z≠0 := by
  intro H
  unfold sc Complex.sinh at H
  have H1 := sub_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (by norm_num))
  obtain ⟨k,Hk⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp H1)
  have Hpi : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have E : (Real.pi:ℂ)*z=(k:ℂ)*(2*Real.pi*I) := by calc
    _ = (Real.pi:ℂ)/2*z- -((Real.pi:ℂ)/2*z) := by ring
    _ = _ := Hk
  have Ez : z=(k:ℂ)*2*I := by
    apply (mul_left_cancel₀ Hpi)
    rw [E]
    ring
  have Him := congrArg Complex.im Ez
  simp at Him
  have Hk' : (k:ℝ)=0 := by
    have H := abs_lt.mp hs
    have H1 : (-1:ℝ)<(k:ℝ) := by linarith [H.1,Him]
    have H2 : (k:ℝ)<1 := by linarith [H.2,Him]
    have HH : -1<k := by exact_mod_cast H1
    have HH' : k<1 := by exact_mod_cast H2
    exact_mod_cast (show k=0 by omega)
  have hk0 : k=0 := by exact_mod_cast Hk'
  apply hz
  rw [Ez,hk0]
  simp

theorem sdC_ne_zero (z : ℂ) (hs : |z.im|<2) : sdC z≠0 := by
  by_cases h : z=0
  · subst z
    rw [sdC_zero]
    exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  · intro H
    exact sc_ne_zero h hs (by rw [← sdC_mul,H,zero_mul])

noncomputable def V (a : ℝ) (z : ℂ) : ℂ :=
  (beta a:ℂ)/(2*sdC (z+(a:ℂ))*sdC (z-(a:ℂ)))

theorem V_analytic (a : ℝ) (z : ℂ) (hz : |z.im|<2) :
    AnalyticAt ℂ (V a) z := by
  have H1 : sdC (z+(a:ℂ))≠0 := sdC_ne_zero _ (by simpa using hz)
  have H2 : sdC (z-(a:ℂ))≠0 := sdC_ne_zero _ (by simpa using hz)
  have A1 : AnalyticAt ℂ (fun w : ℂ=>sdC (w+(a:ℂ))) z :=
    (sdC_analytic _).comp (f:=fun w : ℂ=>w+(a:ℂ)) (x:=z) (by fun_prop)
  have A2 : AnalyticAt ℂ (fun w : ℂ=>sdC (w-(a:ℂ))) z :=
    (sdC_analytic _).comp (f:=fun w : ℂ=>w-(a:ℂ)) (x:=z) (by fun_prop)
  unfold V
  exact analyticAt_const.div ((analyticAt_const.mul A1).mul A2) (mul_ne_zero (mul_ne_zero (by norm_num) H1) H2)

theorem cosh_factor (a : ℝ) (z : ℂ) :
    Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)=2*sc (z+(a:ℂ))*sc (z-(a:ℂ)) := by
  unfold sc beta
  rw [Complex.ofReal_cosh,ofReal_mul]
  have E1 : (Real.pi:ℂ)*z=(Real.pi:ℂ)/2*(z+(a:ℂ))+(Real.pi:ℂ)/2*(z-(a:ℂ)) := by ring
  have E2 : (Real.pi:ℂ)*(a:ℂ)=(Real.pi:ℂ)/2*(z+(a:ℂ))-(Real.pi:ℂ)/2*(z-(a:ℂ)) := by ring
  rw [E1,E2,cosh_add,cosh_sub]
  ring

theorem V_eq (a : ℝ) (z : ℂ) (hd : Complex.cosh ((Real.pi:ℂ)*z)≠(beta a:ℂ)) :
    V a z=(z^2-(a:ℂ)^2)*(beta a:ℂ)/(Complex.cosh ((Real.pi:ℂ)*z)-(beta a:ℂ)) := by
  unfold V
  have H := cosh_factor a z
  rw [← sdC_mul (z+(a:ℂ)),← sdC_mul (z-(a:ℂ))] at H
  have H1 : sdC (z+(a:ℂ))≠0 := by
    intro E
    apply sub_ne_zero.mpr hd
    rw [H,E]
    ring
  have H2 : sdC (z-(a:ℂ))≠0 := by
    intro E
    apply sub_ne_zero.mpr hd
    rw [H,E]
    ring
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) H1) H2) (sub_ne_zero.mpr hd)).2
  rw [H]
  ring

#print axioms sdC_analytic
#print axioms sc_ne_zero
#print axioms V_analytic
#print axioms V_eq
end HilbertComplexWRegular
