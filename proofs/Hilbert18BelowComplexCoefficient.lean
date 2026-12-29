import Hilbert18BelowComplexMatch
open Complex Set Filter
open scoped Topology
namespace Hilbert18BelowComplexCoefficient
open Hilbert18BelowComplexKernel Hilbert18BelowComplexAnalytic Hilbert18BelowComplexMatch Hilbert18BarnesImaginary Hilbert18BarnesComplexCoeff Hilbert18BarnesStrip
set_option maxHeartbeats 1500000
noncomputable def K (z:ℂ):ℂ:=Complex.cos (((Real.pi/2:ℝ):ℂ)*z)
noncomputable def Cint (α:ℝ)(z:ℂ):ℂ:=Complex.exp (W0 z*(Real.log 4+Real.eulerMascheroniConstant:ℝ)+Complex.log (K z)/2+(Real.log 2:ℂ)/4+J (α-1/2) z)

theorem K_pos (z:ℂ)(hz:|z.re|<1):0<(K z).re:=by
  have HR:(((Real.pi/2:ℝ):ℂ)*z).re=Real.pi/2*z.re:=by simp [Complex.mul_re]
  have HI:(((Real.pi/2:ℝ):ℂ)*z).im=Real.pi/2*z.im:=by simp [Complex.mul_im]
  have hk:0<Real.pi/2:=by positivity
  have H:=abs_lt.mp hz
  have Hc:0<Real.cos (Real.pi/2*z.re):=Real.cos_pos_of_mem_Ioo ⟨by nlinarith [mul_lt_mul_of_pos_left H.1 hk],by nlinarith [mul_lt_mul_of_pos_left H.2 hk]⟩
  unfold K
  rw [Complex.cos_eq,HR,HI,← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_sinh]
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add]
  exact mul_pos Hc (Real.cosh_pos _)

theorem Cint_analytic (α:ℝ)(hα:1/2≤α)(z:ℂ)(hz:|z.re|<1):AnalyticAt ℂ (Cint α) z:=by
  have HD:DifferentiableOn ℂ (J (α-1/2)) {z:ℂ | |z.re| < 1}:=by
    intro w hw
    exact (I_diff _ (by linarith) w hw).differentiableWithinAt
  have hO:IsOpen {z:ℂ | |z.re| < 1}:=isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have HJ:=HD.analyticAt (hO.mem_nhds hz)
  have HK:AnalyticAt ℂ K z:=by unfold K;fun_prop
  have Hlog:AnalyticAt ℂ (fun z=>Complex.log (K z)) z:=HK.clog (mem_slitPlane_iff.mpr (Or.inl (K_pos z hz)))
  have HW:AnalyticAt ℂ W0 z:=analyticAt_const.sub ((analyticAt_id.pow 2).div analyticAt_const (by norm_num))
  unfold Cint
  exact ((((HW.mul analyticAt_const).add (Hlog.div analyticAt_const (by norm_num))).add analyticAt_const).add HJ).cexp'

theorem K_real (d:ℝ):K (1-(d:ℂ))=(Real.sin (Real.pi*d/2):ℂ):=by
  unfold K
  rw [show ((Real.pi/2:ℝ):ℂ)*(1-(d:ℂ))=((Real.pi/2-Real.pi*d/2:ℝ):ℂ) by push_cast;ring,← Complex.ofReal_cos,Real.cos_pi_div_two_sub]

theorem log_real(d:ℝ)(hd:0<d)(hd1:d<1):
    Complex.log (K (1-(d:ℂ)))/2+(Real.log 2:ℂ)/4=(Real.log (1-Real.cos (Real.pi*d))/4:ℝ):=by
  have hs:0<Real.sin (Real.pi*d/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have HE:1-Real.cos (Real.pi*d)=2*Real.sin (Real.pi*d/2)^2:=by
    conv_lhs => rw [show Real.pi*d=2*(Real.pi*d/2) by ring,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*d/2)]
  rw [K_real,← Complex.ofReal_log hs.le,HE,Real.log_mul (by norm_num) (pow_ne_zero 2 hs.ne'),Real.log_pow]
  push_cast
  ring

theorem K_minus(u:ℝ):K (-(u:ℂ)*I)=(Real.cosh (Real.pi*u/2):ℂ):=by
  unfold K
  rw [show ((Real.pi/2:ℝ):ℂ)*(-(u:ℂ)*I)= -(((Real.pi*u/2:ℝ):ℂ)*I) by push_cast;ring,Complex.cos_neg,Complex.cos_mul_I,← Complex.ofReal_cosh]

theorem log_minus(u:ℝ):
    Complex.log (K (-(u:ℂ)*I))/2+(Real.log 2:ℂ)/4=(Real.log (1+Real.cosh (Real.pi*u))/4:ℝ):=by
  have hs:=Real.cosh_pos (Real.pi*u/2)
  have HE:1+Real.cosh (Real.pi*u)=2*Real.cosh (Real.pi*u/2)^2:=by
    conv_lhs => rw [show Real.pi*u=2*(Real.pi*u/2) by ring,Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*u/2)]
  rw [K_minus,← Complex.ofReal_log hs.le,HE,Real.log_mul (by norm_num) (pow_ne_zero 2 hs.ne'),Real.log_pow]
  push_cast
  ring

theorem Cint_real (d α:ℝ)(hd:0<d)(hd1:d<1)(hα:1/2≤α):Cint α (1-(d:ℂ))=(HilbertBelowMain.C d α:ℂ):=by
  unfold Cint
  rw [W0_match_real, J_real d (α-1/2) hd hd1 (by linarith)]
  rw [add_assoc _ (Complex.log _/2) _,log_real d hd hd1]
  unfold HilbertBelowMain.C HilbertBelowAbelNormalized.L HilbertBelowSymbol.f HilbertBelowSymbol.g
  rw [mul_zero,Real.cosh_zero,div_one,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem Cint_minus (u α:ℝ)(hu:0≤u)(hα:1/2≤α):Cint α (-(u:ℂ)*I)=(Hilbert18MinusMain.C u α:ℂ):=by
  unfold Cint
  rw [W0_match_minus,J_minus u (α-1/2) hu (by linarith)]
  rw [add_assoc _ (Complex.log _/2) _,log_minus u]
  unfold Hilbert18MinusMain.C Hilbert18MinusAbelNormalized.L HilbertBelowSymbol.f HilbertBelowSymbol.g Hilbert18MinusKernel.beta
  rw [mul_zero,Real.cosh_zero,div_one,sub_neg_eq_add,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem Cint_identity (α:ℝ)(hα:1/2≤α)(z:ℂ)(hz:|z.re|<1):Cint α z=Cbarnes α (1-z):=by
  let U:Set ℂ:={w:ℂ| -1<w.re ∧ w.re<1}
  have hU:Convex ℝ U:=(convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)
  have hL:AnalyticOnNhd ℂ (Cint α) U:=fun w hw=>Cint_analytic α hα w (abs_lt.mpr hw)
  have hR:AnalyticOnNhd ℂ (fun w=>Cbarnes α (1-w)) U:=by
    intro w hw
    have HL:0<(1-w).re:=by simp [Complex.sub_re];linarith [hw.2]
    have HU:(1-w).re<2:=by simp [Complex.sub_re];linarith [hw.1]
    have HN:1-w≠0:=by intro h;rw [h,Complex.zero_re] at HL;linarith
    have H:AnalyticAt ℂ (Cbarnes α) (1-w):=(CregB_analytic α hα _ (by linarith) HU (S_slit _ (by linarith) HU)).div analyticAt_id HN
    exact H.comp (f:=fun w:ℂ=>1-w) (by fun_prop)
  have h0:(0:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ w in 𝓝[≠] (0:ℂ),Cint α w=Cbarnes α (1-w):=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(1:ℝ)/(n+2)
    have hy(n:ℕ):0<y n:=by dsimp [y];positivity
    have hy1(n:ℕ):y n<1:=by dsimp [y];apply (div_lt_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← Complex.ofReal_zero,tendsto_ofReal_iff]
        simpa [y,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
      · exact Eventually.of_forall fun n=>by simpa using (ofReal_ne_zero.mpr (hy n).ne')
    · have H1:0<1-y n:=by linarith [hy1 n]
      have H2:1-y n<1:=by linarith [hy n]
      have H:=Cint_real (1-y n) α H1 H2 hα
      rw [← exact_below _ α H1 H2 hα] at H
      push_cast at H
      simpa using H
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU.isPreconnected h0 hE (abs_lt.mp hz)

theorem exact_minus(u α:ℝ)(hu:0≤u)(hα:1/2≤α):
    Cbarnes α (1+(u:ℂ)*I)=(Hilbert18MinusMain.C u α:ℂ):=by
  have H:=Cint_identity α hα (-(u:ℂ)*I) (by simp [Complex.mul_re])
  rw [Cint_minus u α hu hα] at H
  rw [show (1:ℂ)-(-(u:ℂ)*I)=1+(u:ℂ)*I by ring] at H
  exact H.symm

#print axioms K_pos
#print axioms Cint_analytic
#print axioms K_real
#print axioms log_real
#print axioms K_minus
#print axioms log_minus
#print axioms Cint_real
#print axioms Cint_minus
#print axioms Cint_identity
#print axioms exact_minus
end Hilbert18BelowComplexCoefficient
