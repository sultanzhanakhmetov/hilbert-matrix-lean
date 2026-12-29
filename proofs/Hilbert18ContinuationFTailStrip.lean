import Hilbert18ContinuationFStrip
import Hilbert18ContinuationTailStrip
import HilbertContinuationFTail
open Complex Set Filter
namespace Hilbert18ContinuationFTailStrip
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds Hilbert18ContinuationTailStrip HilbertContinuationFBounds
set_option maxHeartbeats 1800000

noncomputable def ex (r t:ℝ):ℝ:=Real.exp (-(1-r)*t)

theorem exp_product (r t:ℝ):Real.exp (-t)*Real.exp (r*t)=ex r t:=by unfold ex;rw [←Real.exp_add];congr 1;ring

theorem ex_ge (r t:ℝ) (hr:0≤r) (ht:0<t):Real.exp (-t)≤ex r t:=by
  unfold ex
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem ex_ge_sq (r t:ℝ) (hr:0≤r) (ht:0<t):Real.exp (-t)^2≤ex r t:=by
  have H:Real.exp (-t)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  exact (by nlinarith [mul_le_mul_of_nonneg_left H (Real.exp_pos (-t)).le] : Real.exp (-t)^2≤Real.exp (-t)).trans (ex_ge r t hr ht)

theorem L_tail (w:ℂ) (t:ℝ) (hw:|w.re|≤1) (ht:1≤t):‖L w t‖≤14*Real.exp (-t):=by
  have hp:0<t:=by linarith
  have hg:0<G t:=hp.trans_le (G_lower t hp)
  have H:=tail_V w t hw ht
  unfold L cut
  rw [if_neg (not_lt_of_ge ht),Complex.ofReal_zero,mul_zero,sub_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  exact (div_le_self (norm_nonneg _) (ht.trans (G_lower t hp))).trans H

theorem Ld_tail (w:ℂ) (t:ℝ) (hw:|w.re|≤1) (ht:1≤t):‖Ld w t‖≤4*Real.exp (-t):=by
  have hp:0<t:=by linarith
  have hg:0<G t:=hp.trans_le (G_lower t hp)
  have H:=tail_Vd w t hw ht
  unfold Ld cut
  rw [if_neg (not_lt_of_ge ht),Complex.ofReal_zero,mul_zero,add_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  exact (div_le_self (norm_nonneg _) (ht.trans (G_lower t hp))).trans H

noncomputable def FC (b:ℝ):ℝ:=14+14*CT b+98
noncomputable def FdC (b:ℝ):ℝ:=4+4*CT b+14+56

theorem F_tail (b r:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hr:0≤r) (hr1:r≤1) (hw:|w.re|≤r) (ht:1≤t):
    ‖F b w t‖≤FC b*(1+t)*ex r t:=by
  have hp:0<t:=by linarith
  have H1:=L_tail w t (hw.trans hr1) ht
  have H2:=tail_V w t (hw.trans hr1) ht
  have H3:=Hilbert18ContinuationFStrip.S_tail b r w t hb hr hw hp
  have HE:=ex_ge r t hr hp
  have HE2:=ex_ge_sq r t hr hp
  have HS:‖V w t*S b w t‖≤14*CT b*ex r t:=by
    rw [norm_mul]
    refine (mul_le_mul H2 H3 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show 14*Real.exp (-t)*(CT b*Real.exp (r*t))=14*CT b*(Real.exp (-t)*Real.exp (r*t)) by ring,exp_product]
  have HQ:‖(t:ℂ)/2*(V w t)^2‖≤98*t*ex r t:=by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    norm_num
    have Hsq:=pow_le_pow_left₀ (norm_nonneg _) H2 2
    calc
      _ ≤ (t/2)*(14*Real.exp (-t))^2:=mul_le_mul_of_nonneg_left Hsq (by positivity)
      _ = 98*t*Real.exp (-t)^2:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left HE2 (by positivity)
  rw [F_split]
  have H:= (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 HS)) HQ)
  unfold FC
  have HCT:0≤CT b:=by unfold CT;positivity
  nlinarith only [H,mul_le_mul_of_nonneg_left HE (show 0≤(14:ℝ) by norm_num),
    mul_nonneg (show 0≤14+14*CT b by positivity) (show 0≤t*ex r t by unfold ex;positivity),
    show 0≤ex r t by unfold ex;positivity]

theorem Fd_tail (b r:ℝ) (w:ℂ) (t:ℝ) (hb:0≤b) (hr:0≤r) (hr1:r≤1) (hw:|w.re|≤r) (ht:1≤t):
    ‖Fd b w t‖≤FdC b*(1+t)*ex r t:=by
  have hp:0<t:=by linarith
  have H1:=Ld_tail w t (hw.trans hr1) ht
  have H2:=tail_Vd w t (hw.trans hr1) ht
  have H3:=tail_V w t (hw.trans hr1) ht
  have H4:=Hilbert18ContinuationFStrip.S_tail b r w t hb hr hw hp
  have HE:=ex_ge r t hr hp
  have HE2:=ex_ge_sq r t hr hp
  have HS:‖Vd w t*S b w t‖≤4*CT b*ex r t:=by
    rw [norm_mul]
    refine (mul_le_mul H2 H4 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show 4*Real.exp (-t)*(CT b*Real.exp (r*t))=4*CT b*(Real.exp (-t)*Real.exp (r*t)) by ring,exp_product]
  have HX:‖V w t*(t*Complex.exp (-w*t))‖≤14*t*ex r t:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (mul_le_mul H3 (mul_le_mul_of_nonneg_left (Hilbert18ContinuationFStrip.exp_w_bound_re r w t hw hp) hp.le) (by positivity) (by positivity)).trans_eq ?_
    rw [show 14*Real.exp (-t)*(t*Real.exp (r*t))=14*t*(Real.exp (-t)*Real.exp (r*t)) by ring,exp_product]
  have HQ:‖(t:ℂ)*V w t*Vd w t‖≤56*t*ex r t:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left H3 hp.le) H2 (norm_nonneg _) (by positivity)).trans ?_
    rw [show t*(14*Real.exp (-t))*(4*Real.exp (-t))=56*t*Real.exp (-t)^2 by ring]
    exact mul_le_mul_of_nonneg_left HE2 (by positivity)
  rw [Fd_split]
  have H:=(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 HS)) HX)) HQ)
  unfold FdC
  have HCT:0≤CT b:=by unfold CT;positivity
  nlinarith only [H,mul_le_mul_of_nonneg_left HE (show 0≤(4:ℝ) by norm_num),
    mul_nonneg (show 0≤4+4*CT b by positivity) (show 0≤t*ex r t by unfold ex;positivity),
    show 0≤ex r t by unfold ex;positivity]

#print axioms exp_product
#print axioms ex_ge
#print axioms ex_ge_sq
#print axioms L_tail
#print axioms Ld_tail
#print axioms F_tail
#print axioms Fd_tail
end Hilbert18ContinuationFTailStrip
