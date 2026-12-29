import HilbertBelowKernelRegular
open Set Filter
open scoped Topology
namespace HilbertBelowKernelSign
open HilbertBelowKernel
set_option maxHeartbeats 1500000

noncomputable def σ (d:ℝ):ℝ:=if d<1/2 then -1 else 1

theorem sigma_abs (d:ℝ):|σ d|=1:=by unfold σ;split_ifs <;> norm_num

theorem w_pos_half (d t:ℝ) (hd:1/2≤d) (hd1:d<1):0≤w d t:=by
  have H (s:ℝ) (hs:0<s):0≤w d s:=by
    have Hs:=w_hyperbolic d s hs
    have E:Real.sinh s=2*Real.sinh (s/2)*Real.cosh (s/2):=by
      rw [show s=s/2+s/2 by ring,Real.sinh_add];ring
    have hS:0<Real.sinh s:=Real.sinh_pos_iff.mpr hs
    have hS2:0<Real.sinh (s/2):=Real.sinh_pos_iff.mpr (by linarith)
    have HC:Real.cosh ((1-d)*s)≤Real.cosh (s/2):=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by nlinarith : 0≤(1-d)*s),abs_of_nonneg (by linarith:0≤s/2)];nlinarith)
    have EQ:1/(2*Real.sinh (s/2))=Real.cosh (s/2)/Real.sinh s:=by rw [eq_div_iff hS.ne',E];field_simp [hS2.ne']
    rw [EQ] at Hs
    have P:=sub_nonneg.mpr (div_le_div_of_nonneg_right HC hS.le)
    rw [← Hs] at P
    exact nonneg_of_mul_nonneg_right P hs
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← w_even]
    exact H (-t) (by linarith)
  · simp [w,w0]
    nlinarith [mul_nonneg (show 0≤d-1/2 by linarith) (show 0≤3/2-d by linarith)]
  · exact H t ht

theorem w_neg_half (d t:ℝ) (hd:0<d) (hd1:d≤1/2):w d t≤0:=by
  have H (s:ℝ) (hs:0<s):w d s≤0:=by
    have Hs:=w_hyperbolic d s hs
    have E:Real.sinh s=2*Real.sinh (s/2)*Real.cosh (s/2):=by
      rw [show s=s/2+s/2 by ring,Real.sinh_add];ring
    have hS:0<Real.sinh s:=Real.sinh_pos_iff.mpr hs
    have hS2:0<Real.sinh (s/2):=Real.sinh_pos_iff.mpr (by linarith)
    have HC:Real.cosh (s/2)≤Real.cosh ((1-d)*s):=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (by linarith:0≤s/2),abs_of_nonneg (by nlinarith : 0≤(1-d)*s)];nlinarith)
    have EQ:1/(2*Real.sinh (s/2))=Real.cosh (s/2)/Real.sinh s:=by rw [eq_div_iff hS.ne',E];field_simp [hS2.ne']
    rw [EQ] at Hs
    have P:=sub_nonpos.mpr (div_le_div_of_nonneg_right HC hS.le)
    rw [← Hs] at P
    exact nonpos_of_mul_nonpos_right P hs
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [← w_even]
    exact H (-t) (by linarith)
  · simp [w,w0]
    nlinarith [mul_nonneg (show 0≤1/2-d by linarith) (show 0≤3/2-d by linarith)]
  · exact H t ht

theorem abs_w_eq (d t:ℝ) (hd:0<d) (hd1:d<1):|w d t|=σ d*w d t:=by
  unfold σ
  split_ifs with h
  · rw [abs_of_nonpos (w_neg_half d t hd h.le),neg_one_mul]
  · rw [abs_of_nonneg (w_pos_half d t (le_of_not_gt h) hd1),one_mul]

#print axioms sigma_abs
#print axioms w_pos_half
#print axioms w_neg_half
#print axioms abs_w_eq
end HilbertBelowKernelSign
