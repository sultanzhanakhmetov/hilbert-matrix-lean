import Hilbert18MinusKernel
open Set Filter
namespace Hilbert18MinusKernelSign
open Hilbert18MinusKernel
noncomputable def σ (_:ℝ):ℝ:=1
theorem sigma_abs(d:ℝ):|σ d|=1:=by simp [σ]
theorem w_pos(d t:ℝ):0≤w d t:=by
  have H (s:ℝ) (hs:0<s):0≤w d s:=by
    have Hs:=w_hyperbolic d s hs
    have E:Real.sinh s=2*Real.sinh (s/2)*Real.cosh (s/2):=by
      rw [show s=s/2+s/2 by ring,Real.sinh_add];ring
    have hS:0<Real.sinh s:=Real.sinh_pos_iff.mpr hs
    have hS2:0<Real.sinh (s/2):=Real.sinh_pos_iff.mpr (by linarith)
    have EQ:1/(2*Real.sinh (s/2))=Real.cosh (s/2)/Real.sinh s:=by rw [eq_div_iff hS.ne',E];field_simp [hS2.ne']
    rw [EQ] at Hs
    have HC:Real.cos (d*s)≤Real.cosh (s/2):=(Real.cos_le_one _).trans (Real.one_le_cosh _)
    have P:=sub_nonneg.mpr (div_le_div_of_nonneg_right HC hS.le)
    rw [← Hs] at P
    exact nonneg_of_mul_nonneg_right P hs
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← w_even];exact H (-t) (by linarith)
  · rw [w_zero];unfold w0;positivity
  · exact H t ht
theorem abs_w_eq(d t:ℝ)(hd:0≤d)(hd1:True):|w d t|=σ d*w d t:=by rw [abs_of_nonneg (w_pos d t),σ,one_mul]
#print axioms sigma_abs
#print axioms w_pos
#print axioms abs_w_eq
end Hilbert18MinusKernelSign
