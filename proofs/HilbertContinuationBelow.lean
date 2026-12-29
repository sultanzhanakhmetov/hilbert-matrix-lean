import HilbertContinuationCoefficient
import HilbertContinuationISplit
import HilbertBelowTheorem6
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertContinuationBelow
open HilbertContinuationCoefficient HilbertContinuationKernel HilbertContinuationLog HilbertContinuationISplit HilbertBelowConstantSplit HilbertBelowKernelSplit HilbertBelowSplitIntegrability HilbertBelowCoefficient HilbertBelowTheorem6
set_option maxHeartbeats 2000000

theorem V_eq (d t:ℝ) (ht:0<t):V (d:ℂ) t=(vD d t:ℂ):=by
  unfold V vD HilbertStatement.v
  simp only [if_neg ht.ne',abs_of_pos ht,zero_mul,Real.cos_zero]
  rw [← Complex.ofReal_mul,← Complex.ofReal_cosh]
  push_cast
  try rfl
  have hn:Real.exp (2*t)-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hn]
  <;> ring

theorem V0_eq (d:ℝ):V0 (d:ℂ)=(v0D d:ℂ):=by unfold V0 v0D;push_cast;rfl

theorem regD_integrable (d:ℝ) (hd:0<d) (hd1:d<1):IntegrableOn (regD d) (Ioi 0):=by
  apply ((HilbertBelowSplitIntegrability.Lw_integrable d hd hd1).sub (HilbertBelowLinearU.reg_integrable d hd)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold HilbertBelowAbelLimit.LIntegrand regD HilbertBelowLinearU.reg v0D
  rw [Pi.sub_apply,split_w d t ht,v0_split]
  by_cases h:t<1 <;> simp [h] <;> ring

theorem quad_integrable (d:ℝ) (hd:0<d) (hd1:d<1):IntegrableOn (fun t=>t*(vD d t)^2) (Ioi 0):=by
  obtain ⟨M,hM,HM⟩:=vD_bound d hd hd1
  let η:=min d (1/2)
  have hη:0<η:=lt_min hd (by norm_num)
  simpa [pow_two,mul_assoc] using weighted_product_integrable (vD d) (vD d) (vD_measurable d) (vD_measurable d) η M M hη hM.le hM.le HM HM

theorem I_below (d b:ℝ) (hd:0<d) (hd1:d<1) (hb:0≤b):
    HilbertContinuationAnalytic.I b (d:ℂ)=
      ((∫ t in Ioi (0:ℝ),regD d t)+JD d b+
       (∫ t in Ioi (0:ℝ),vD d t*Real.exp (-t/2))-
       (∫ t in Ioi (0:ℝ),vD d t*Real.exp (-d*t))+QD d:ℝ):=by
  have HR:IntegrableOn (RK (vD d) (v0D d)) (Ioi 0):=regD_integrable d hd hd1
  rw [I_split b hb (d:ℂ) (by simpa using hd.le) (vD d) (v0D d) (vD_measurable d) (vD_integrable d hd hd1) HR (quad_integrable d hd hd1) (V_eq d) (V0_eq d)]
  have HJ:(fun t=>vD d t*HilbertContinuationIntegralDefinitions.jmul b t)=(fun t=>vD d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))):=by funext t;unfold HilbertContinuationIntegralDefinitions.jmul;ring
  rw [HJ]
  have HC:(fun t:ℝ=>(vD d t:ℂ)*Complex.exp (-(d:ℂ)*t))=(fun t:ℝ=>((vD d t*Real.exp (-d*t):ℝ):ℂ)):=by funext t;push_cast;rfl
  rw [HC,integral_complex_ofReal]
  unfold JD QD
  change _ = _
  simp only [RK,regD]
  push_cast
  try rfl

theorem H0_below (d:ℝ) (hd:0<d):H0 (d:ℂ)=(hzero d:ℂ):=by
  rw [H0_eq _ (Complex.ofReal_ne_zero.mpr hd.ne')]
  unfold hzero
  push_cast
  rfl

theorem E_below (d b:ℝ) (hd:0<d) (hd1:d<1) (hb:0≤b):
    E b (d:ℂ)=((Real.exp (LstarD d+JD d b)*Hminus d (1/2)/Hminus d d:ℝ):ℂ):=by
  unfold E
  rw [V0_eq,H0_below d hd,← Complex.ofReal_log (hzero_pos d hd hd1).le,I_below d b hd hd1 hb]
  unfold LstarD Hminus
  rw [show (fun t:ℝ=>vD d t*Real.exp (-(1/2:ℝ)*t))=(fun t:ℝ=>vD d t*Real.exp (-t/2)) by funext t;congr 2;ring]
  rw [← Real.exp_add,← Real.exp_sub]
  push_cast
  try rfl
  congr 1
  ring

theorem Cext_below (d α:ℝ) (hd:0<d) (hd1:d<1) (hα:1/2≤α):
    Cext α (d:ℂ)=(Carticle d α:ℂ):=by
  unfold Cext Creg Carticle Bimag
  rw [E_below d (α-1/2) hd hd1 (by linarith)]
  have H:=Complex.Gamma_add_one (s:=2*(d:ℂ)) (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hd.ne'))
  rw [add_comm 1 (2*(d:ℂ)),H]
  push_cast
  try rfl
  simp only [← Complex.Gamma_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hd.ne',Complex.Gamma_ne_zero_of_re_pos (by simp;linarith : 0<(1/2+(d:ℂ)).re),Complex.Gamma_ne_zero_of_re_pos (by simp;linarith : 0<(((α-1/2:ℝ):ℂ)+(d:ℂ)).re)]
  <;> ring

#print axioms V_eq
#print axioms V0_eq
#print axioms regD_integrable
#print axioms quad_integrable
#print axioms I_below
#print axioms H0_below
#print axioms E_below
#print axioms Cext_below
end HilbertContinuationBelow
