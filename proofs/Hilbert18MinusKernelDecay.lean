import Hilbert18MinusKernel
open Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18MinusKernelDecay
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
theorem w_bound (d:ℝ) (hd:0≤d) (hd1:True):
    ∃ C>0,∀ t≥0,|w d t|≤C*Real.exp (-((1/2:ℝ))*t) := by
  let η:=(1/2:ℝ)
  have hη:0<η:=by norm_num
  have Hc:Continuous (fun t:ℝ=>|w d t| *Real.exp (η*t)):=(w_contDiff d).continuous.abs.mul (by fun_prop)
  obtain ⟨u,hu,HU⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num: (0:ℝ)≤1)) Hc.continuousOn
  let C:=1+|w d u| *Real.exp (η*u)+3/(1-Real.exp (-1))
  have hp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro t ht
  by_cases h:1≤t
  · exact (show |w d t|≤3/(1-Real.exp (-1))*Real.exp (-(1/2:ℝ)*t) by rw [show -(1/2:ℝ)*t= -t/2 by ring];exact w_tail d t h).trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith [abs_nonneg (w d u),mul_nonneg (abs_nonneg (w d u)) (Real.exp_nonneg (η*u))]) (Real.exp_nonneg _))
  · have H:=HU (show t∈Icc (0:ℝ) 1 from ⟨ht,le_of_not_ge h⟩)
    have H' : |w d t| *Real.exp (η*t)≤C:=H.trans (by dsimp [C];linarith [show 0≤3/(1-Real.exp (-1)) by positivity])
    rw [show -(η)*t= -(η*t) by ring,Real.exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr H'


#print axioms w_bound
end Hilbert18MinusKernelDecay
