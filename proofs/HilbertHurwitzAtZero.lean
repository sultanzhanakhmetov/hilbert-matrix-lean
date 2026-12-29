import HilbertHurwitzDerivative
import HilbertHurwitzDuplication
open Complex Set Filter
open scoped Topology
namespace HilbertHurwitzAtZero
open HilbertHurwitzDerivative HilbertHurwitzMellinIdentity HilbertHurwitzDuplication HilbertZetaPoleCleared HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1500000

theorem half_eq (z:ℂ) (hz:z≠1):HZ ((1/2:ℝ):UnitAddCircle) z=((2:ℂ)^z-1)*riemannZeta z:=by
  have H:=HZ_dup 1 (by norm_num) (by norm_num) z hz
  norm_num at H
  rw [param_one] at H
  linear_combination H

theorem quarter_sum (z:ℂ) (hz:z≠1):
    HZ ((1/4:ℝ):UnitAddCircle) z+HZ ((3/4:ℝ):UnitAddCircle) z=
      (2:ℂ)^z*((2:ℂ)^z-1)*riemannZeta z:=by
  have H:=HZ_dup (1/2) (by norm_num) (by norm_num) z hz
  norm_num at H
  rw [half_eq z hz] at H
  linear_combination H

theorem riemann_derivative_zero : HasDerivAt riemannZeta
    (-(Real.log (2*Real.pi):ℂ)/2) 0:=by
  have Hdiff:=hurwitz_diff_derivative (1/2) (by norm_num) (by norm_num)
  have E:diff (1/2)=ᶠ[𝓝 (0:ℂ)](fun z=>((2:ℂ)^z-2)*riemannZeta z):=by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num:(0:ℂ)≠1)] with z hz
    unfold diff HilbertHurwitzMellinIdentity.hz
    change HZ ((1/2:ℝ):UnitAddCircle) z-HZ ((1:ℝ):UnitAddCircle) z=_
    rw [param_one,half_eq z hz]
    ring
  have H1:=Hdiff.congr_of_eventuallyEq E.symm
  have HD:DifferentiableAt ℂ riemannZeta 0:=differentiableAt_riemannZeta (by norm_num)
  have HC:HasDerivAt (fun z:ℂ=>(2:ℂ)^z) (Complex.log 2) 0:=by
    simpa using (hasStrictDerivAt_const_cpow (x:=(2:ℂ)) (y:=(0:ℂ)) (Or.inl (by norm_num))).hasDerivAt
  have H2:= (HC.sub_const (2:ℂ)).mul HD.hasDerivAt
  have HH:=H1.unique H2
  have Hreal:Complex.log (2:ℂ)=(Real.log 2:ℂ):=by exact (Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  simp only [cpow_zero,riemannZeta_zero] at HH
  rw [Real.Gamma_one_half_eq,Real.log_sqrt Real.pi_pos.le,Hreal] at HH
  have Hlog:Real.log (2*Real.pi)=Real.log 2+Real.log Real.pi:=Real.log_mul (by norm_num) Real.pi_ne_zero
  rw [Hlog]
  convert HD.hasDerivAt using 1
  push_cast at HH ⊢
  linear_combination -HH

theorem hurwitz_derivative_zero (q:ℝ) (hq:0<q) (hq1:q≤1):
    HasDerivAt (HZ (q:UnitAddCircle)) ((Real.log (Real.Gamma q):ℂ)-(Real.log (2*Real.pi):ℂ)/2) 0:=by
  have H:= (hurwitz_diff_derivative q hq hq1).add riemann_derivative_zero
  have E:(fun z=>diff q z+riemannZeta z)=HZ (q:UnitAddCircle):=by
    funext z
    unfold diff HilbertHurwitzMellinIdentity.hz
    change HZ (q:UnitAddCircle) z-HZ ((1:ℝ):UnitAddCircle) z+riemannZeta z=HZ (q:UnitAddCircle) z
    rw [param_one];ring
  change HasDerivAt (fun z=>diff q z+riemannZeta z) _ 0 at H
  rw [E] at H
  simpa [sub_eq_add_neg,neg_div] using H

theorem hurwitz_value_zero (q:ℝ) (hq:0<q) (hq1:q≤1):HZ (q:UnitAddCircle) 0=(1/2:ℂ)-(q:ℂ):=by
  have H:=normalized_eq_diff q hq hq1 (z:=(0:ℂ)) (by norm_num)
  unfold normalized diff HilbertHurwitzMellinIdentity.hz at H
  simp only [zero_mul,zero_add,Complex.Gamma_one,div_one] at H
  change (1:ℂ)-q=HZ (q:UnitAddCircle) 0-HZ ((1:ℝ):UnitAddCircle) 0 at H
  rw [param_one,riemannZeta_zero] at H
  linear_combination -H

#print axioms half_eq
#print axioms quarter_sum
#print axioms riemann_derivative_zero
#print axioms hurwitz_derivative_zero
#print axioms hurwitz_value_zero
end HilbertHurwitzAtZero
