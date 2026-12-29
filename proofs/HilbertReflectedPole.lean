import HilbertComplexWRegular
import HilbertReflectedGammaRegular
open Filter Set Complex
open scoped Topology
namespace HilbertReflectedPole
open HilbertComplexWRegular HilbertReflectedGammaRegular HilbertReflectedGammaBound
set_option maxHeartbeats 1000000

noncomputable def Wc (a : ℝ) (z : ℂ) : ℂ := V a z/(z^2+1/4)
noncomputable def F (a b : ℝ) (z : ℂ) : ℂ := 2*I*V a z*regular b z/(z+I/2)
noncomputable def reflected (a b : ℝ) (z : ℂ) : ℂ := F a b z/(2+2*I*z)

theorem factor_quad (z : ℂ) : z^2+1/4=(z-I/2)*(z+I/2) := by
  ring_nf
  rw [I_sq]
  ring

theorem F_analytic (a b : ℝ) (z : ℂ) (hb : 0≤b)
    (hz0 : -1/2<z.im) (hz1 : z.im<3/2) (hbz : b=0 ∨ 0<b+z.im) :
    AnalyticAt ℂ (F a b) z := by
  have hz2 : |z.im|<2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have Hnz : z+I/2≠0 := by
    intro E
    have EE := congrArg Complex.im E
    have EI : (I/2:ℂ).im=1/2 := by norm_num [Complex.div_im]
    rw [add_im,EI,zero_im] at EE
    linarith
  unfold F
  exact ((analyticAt_const.mul (V_analytic a z hz2)).mul (regular_analytic b z hb hz0 hz1 hbz)).div
    (analyticAt_id.add analyticAt_const) Hnz

theorem reflected_eq (a b : ℝ) (z : ℂ) (hz : z.re≠0) :
    reflected a b z=Wc a z*quotient b z := by
  have Hplus : z+I/2≠0 := by
    intro E
    apply hz
    have HH := congrArg Complex.re E
    simpa [Complex.div_re] using HH
  have Hminus : z-I/2≠0 := by
    intro E
    apply hz
    have HH := congrArg Complex.re E
    simpa [Complex.div_re] using HH
  have Htwo : 2+2*I*z≠0 := by
    intro E
    apply hz
    have HH := congrArg Complex.im E
    simp at HH
    linarith
  have Hquad : z^2+1/4≠0 := by rw [factor_quad]; exact mul_ne_zero Hminus Hplus
  unfold reflected F Wc
  apply (div_eq_iff Htwo).2
  rw [mul_assoc (V a z / (z^2+1/4)),regular_eq b z hz]
  rw [factor_quad]
  have E : (1+2*I*z)=2*I*(z-I/2) := by ring_nf;rw [I_sq];ring
  rw [E]
  generalize h : z-I/2 = u at Hminus ⊢
  generalize h' : z+I/2 = v at Hplus ⊢
  field_simp [Hplus,Hminus]

theorem reflected_analytic_away (a b : ℝ) (z : ℂ) (hb : 0≤b)
    (hz0 : -1/2<z.im) (hz1 : z.im<3/2) (hbz : b=0 ∨ 0<b+z.im) (hz : z≠I) :
    AnalyticAt ℂ (reflected a b) z := by
  have Hnz : 2+2*I*z≠0 := by
    intro E
    apply hz
    have HH := congrArg (fun w : ℂ => w*I) E
    simp only [zero_mul] at HH
    have H : (2+2*I*z)*I=2*I-2*z := by ring_nf;rw [I_sq];ring
    rw [H] at HH
    apply Complex.ext
    · have E := congrArg Complex.re HH
      simp at E
      simpa using E
    · have E := congrArg Complex.im HH
      simp at E
      simp only [I_im]; linarith
  unfold reflected
  exact (F_analytic a b z hb hz0 hz1 hbz).div
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ=>2+2*I*w) z) Hnz

theorem cancellation_half (a b : ℝ) (hb : 0≤b) :
    AnalyticAt ℂ (reflected a b) (I/2) := by
  have H : (I/2:ℂ).im=1/2 := by norm_num [Complex.div_im]
  apply reflected_analytic_away a b _ hb
  · rw [H];norm_num
  · rw [H];norm_num
  · right; rw [H];linarith
  · intro E
    have EE := congrArg Complex.im E
    rw [H,I_im] at EE
    norm_num at EE

noncomputable def residue (a b : ℝ) : ℂ := F a b I/(2*I)
noncomputable def regularPart (a b : ℝ) (z : ℂ) : ℂ := dslope (F a b) I z/(2*I)

theorem pole_split (a b : ℝ) (z : ℂ) (hz : z≠I) :
    reflected a b z=residue a b/(z-I)+regularPart a b z := by
  unfold reflected residue regularPart
  rw [dslope_of_ne _ hz,slope_def_field,show 2+2*I*z=(2*I)*(z-I) by ring_nf;rw [I_sq];ring]
  field_simp [sub_ne_zero.mpr hz,I_ne_zero]
  ring

theorem regularPart_analytic (a b : ℝ) (z : ℂ) (hb : 0≤b)
    (hz0 : -1/2<z.im) (hz1 : z.im<3/2) (hbz : b=0 ∨ 0<b+z.im) :
    AnalyticAt ℂ (regularPart a b) z := by
  unfold regularPart
  apply AnalyticAt.div _ analyticAt_const (mul_ne_zero (by norm_num) I_ne_zero)
  by_cases h : z=I
  · subst z
    obtain ⟨p,hp⟩ := F_analytic a b I hb hz0 hz1 hbz
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have HH : AnalyticAt ℂ (fun z=> (F a b z-F a b I)/(z-I)) z :=
      ((F_analytic a b z hb hz0 hz1 hbz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h)
    apply HH.congr
    filter_upwards [isOpen_ne.mem_nhds h] with w hw
    rw [dslope_of_ne _ hw,slope_def_field]

#print axioms reflected_eq
#print axioms cancellation_half
#print axioms pole_split
#print axioms regularPart_analytic
end HilbertReflectedPole
