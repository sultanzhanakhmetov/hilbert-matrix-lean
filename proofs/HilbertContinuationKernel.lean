import HilbertComplexHyperbolicBounds
import HilbertStatement
open Complex Set Filter
namespace HilbertContinuationKernel
open HilbertComplexHyperbolicBounds HilbertStatement
set_option maxHeartbeats 1500000

noncomputable def V (w:ℂ) (t:ℝ):ℂ:=
  (v 0 t:ℂ)+2*(1-Complex.cosh (w*t))/((t:ℂ)*(Real.exp (2*t)-1:ℝ))
noncomputable def V0 (w:ℂ):ℂ:=1/8-w^2/2
noncomputable def Vd (w:ℂ) (t:ℝ):ℂ:=
  -2*Complex.sinh (w*t)/(Real.exp (2*t)-1:ℝ)

theorem V_deriv (w:ℂ) (t:ℝ) (ht:0<t):HasDerivAt (fun w=>V w t) (Vd w t) w:=by
  have H:HasDerivAt (fun w:ℂ=>Complex.cosh (w*t)) (Complex.sinh (w*t)*(t:ℂ)) w:=by
    simpa [Function.comp_def,id] using (Complex.hasDerivAt_cosh (w*t)).comp w ((hasDerivAt_id w).mul_const (t:ℂ))
  unfold V Vd
  have HH:=((H.const_sub 1).const_mul (2:ℂ)).div_const ((t:ℂ)*(Real.exp (2*t)-1:ℝ))
  convert HH.const_add (v 0 t:ℂ) using 1
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  <;> ring

theorem denom_lower (t:ℝ) (ht:0<t):2*t≤Real.exp (2*t)-1:=by
  linarith [Real.add_one_le_exp (2*t)]

theorem denom_tail (t:ℝ) (ht:1≤t):Real.exp (2*t)/2≤Real.exp (2*t)-1:=by
  linarith [Real.add_one_le_exp (2*t)]

theorem denom_delta (t:ℝ) (ht:0<t) (ht1:t≤1):
    0≤1-2*t/(Real.exp (2*t)-1) ∧ 1-2*t/(Real.exp (2*t)-1)≤2*Real.exp 2*t:=by
  have hd:0<Real.exp (2*t)-1:=(mul_pos (by norm_num:0<(2:ℝ)) ht).trans_le (denom_lower t ht)
  have H0:0≤1-2*t/(Real.exp (2*t)-1):=sub_nonneg.mpr ((div_le_one hd).mpr (denom_lower t ht))
  refine ⟨H0,?_⟩
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp ((2*t:ℝ):ℂ) 2
  have H1:|Real.exp (2*t)-1-2*t|≤(2*t)^2*Real.exp (2*t):=by
    norm_num [Finset.sum_range_succ,Nat.factorial,←Complex.ofReal_exp,←Complex.ofReal_add,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le,abs_of_pos (by linarith:0<2*t)] at H ⊢
    have E:Complex.exp (2*(t:ℂ))-(1+2*(t:ℂ))=((Real.exp (2*t)-(1+2*t):ℝ):ℂ):=by push_cast <;> rfl
    rw [E,Complex.norm_real,Real.norm_eq_abs] at H
    simpa [sub_sub] using H
  have H2:Real.exp (2*t)-1-2*t≤(2*t)^2*Real.exp 2:=by
    refine (le_abs_self _).trans (H1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg _)))
  calc
    _ = (Real.exp (2*t)-1-2*t)/(Real.exp (2*t)-1):=by field_simp [hd.ne']
    _ ≤ _:=by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [H2,mul_le_mul_of_nonneg_left (denom_lower t ht) (show 0≤2*Real.exp 2*t by positivity)]


#print axioms V_deriv
#print axioms denom_lower
#print axioms denom_tail
#print axioms denom_delta
end HilbertContinuationKernel
