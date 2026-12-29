import HilbertBelowKernelRegular
import FourierPair
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowKernelDecay
open HilbertBelowKernel HilbertBelowKernelRegular
set_option maxHeartbeats 1500000

theorem w_contDiff (d:ℝ):ContDiff ℝ 1 (w d):=by
  rw [← funext (W_eq d)]
  exact contDiff_iff_contDiffAt.mpr (fun t=>(W_analytic d t).contDiffAt)

theorem w_tail (d t:ℝ) (hd:0<d) (hd1:d<1) (ht:1≤t):
    |w d t|≤3/(1-Real.exp (-1))*Real.exp (-(min d (1/2))*t) := by
  have hp:0<t:=by linarith
  have hden:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have h1:1-Real.exp (-1)≤1-Real.exp (-t):=by
    gcongr
  have h2:1-Real.exp (-1)≤1-Real.exp (-2*t):=by
    gcongr
    linarith
  let η:=min d (1/2)
  have H1:Real.exp (-t/2)≤Real.exp (-η*t):=by
    apply Real.exp_le_exp.mpr
    have E:=mul_le_mul_of_nonneg_right (min_le_right d (1/2)) hp.le
    dsimp [η]
    linarith
  have H2:Real.exp (-d*t)≤Real.exp (-η*t):=by
    apply Real.exp_le_exp.mpr
    have E:=mul_le_mul_of_nonneg_right (min_le_left d (1/2)) hp.le
    dsimp [η]
    linarith
  have H3:Real.exp (-(2-d)*t)≤Real.exp (-η*t):=by
    apply Real.exp_le_exp.mpr
    have E:=mul_le_mul_of_nonneg_right (show η≤2-d by dsimp [η];linarith [min_le_right d (1/2)]) hp.le
    linarith
  unfold w
  simp only [if_neg hp.ne',abs_of_pos hp]
  rw [abs_div,abs_of_pos hp]
  let A:=Real.exp (-t/2)/(1-Real.exp (-t))
  let B:=(Real.exp (-d*t)+Real.exp (-(2-d)*t))/(1-Real.exp (-2*t))
  have hA:0≤A:=div_nonneg (Real.exp_nonneg _) (hden.le.trans h1)
  have hB:0≤B:=div_nonneg (by positivity) (hden.le.trans h2)
  have H:|A-B|≤A+B:=by
    simpa [sub_eq_add_neg,abs_neg,abs_of_nonneg hA,abs_of_nonneg hB] using abs_add_le A (-B)
  calc
    _ ≤ (A+B)/t:=div_le_div_of_nonneg_right H hp.le
    _ ≤ A+B:=div_le_self (add_nonneg hA hB) ht
    _ ≤ Real.exp (-η*t)/(1-Real.exp (-1))+(2*Real.exp (-η*t))/(1-Real.exp (-1)):=by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right H1 (hden.le.trans h1)).trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden h1)
      · exact (div_le_div_of_nonneg_right (by linarith [H2,H3]) (hden.le.trans h2)).trans (div_le_div_of_nonneg_left (by positivity) hden h2)
    _ = _:=by dsimp [η];ring

theorem w_bound (d:ℝ) (hd:0<d) (hd1:d<1):
    ∃ C>0,∀ t≥0,|w d t|≤C*Real.exp (-(min d (1/2))*t) := by
  let η:=min d (1/2)
  have hη:0<η:=lt_min hd (by norm_num)
  have Hc:Continuous (fun t:ℝ=>|w d t| *Real.exp (η*t)):=(w_contDiff d).continuous.abs.mul (by fun_prop)
  obtain ⟨u,hu,HU⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num: (0:ℝ)≤1)) Hc.continuousOn
  let C:=1+|w d u| *Real.exp (η*u)+3/(1-Real.exp (-1))
  have hp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro t ht
  by_cases h:1≤t
  · exact (w_tail d t hd hd1 h).trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith [abs_nonneg (w d u),mul_nonneg (abs_nonneg (w d u)) (Real.exp_nonneg (η*u))]) (Real.exp_nonneg _))
  · have H:=HU (show t∈Icc (0:ℝ) 1 from ⟨ht,le_of_not_ge h⟩)
    have H' : |w d t| *Real.exp (η*t)≤C:=H.trans (by dsimp [C];linarith [show 0≤3/(1-Real.exp (-1)) by positivity])
    rw [show -(η)*t= -(η*t) by ring,Real.exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr H'

#print axioms w_contDiff
#print axioms w_tail
#print axioms w_bound
end HilbertBelowKernelDecay
