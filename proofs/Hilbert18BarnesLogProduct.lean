import Hilbert18BarnesContinuation
open Complex Set Filter MeasureTheory Finset
open scoped Topology
namespace Hilbert18BarnesLogProduct
open Hilbert18BarnesContinuation Hilbert18BarnesBounds Hilbert18BarnesDerivative Hilbert18BarnesZeta Hilbert18BarnesReal Hilbert18BarnesTerms HilbertBelowKernel HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1800000

theorem M_zero (d b:ℝ):M d b 0=(w0 d:ℂ):=by
  simp [M,normalized,Complex.Gamma_one]

theorem E_zero (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    ∑ i:Fin 26,((terms d b i).1:ℂ)*EqTerm ((terms d b i).2/2) 0=(w0 d:ℂ):=by
  have H:=M_eq_E d b hd hd2 hb 0 (by norm_num) (by norm_num) (by norm_num)
  simpa [E,M_zero] using H.symm

theorem E_derivative (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    (deriv (E d b) 0).re =
      -Real.log 2*w0 d-∑ i:Fin 26,(terms d b i).1*Real.log (barnesG ((terms d b i).2/2)):=by
  have Hq(i:Fin 26):0<(terms d b i).2/2:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  have HA:HasDerivAt (fun s:ℂ=>(2:ℂ)^s) (Complex.log 2) 0:=by
    simpa using (hasStrictDerivAt_const_cpow (x:=(2:ℂ)) (y:=(0:ℂ)) (Or.inl (by norm_num))).hasDerivAt
  have HA':HasDerivAt (fun s:ℂ=>(2:ℂ)^s) (Complex.log 2) ((fun s:ℂ=>-s) 0):=by simpa using HA
  have HP:HasDerivAt (fun s:ℂ=>(2:ℂ)^(-s)) (-Complex.log 2) 0:=by
    simpa [Function.comp_def] using HA'.comp 0 ((hasDerivAt_id (0:ℂ)).neg)
  have HS:HasDerivAt (fun s:ℂ=>∑ i:Fin 26,((terms d b i).1:ℂ)*EqTerm ((terms d b i).2/2) s)
      (∑ i:Fin 26,((terms d b i).1:ℂ)*deriv (EqTerm ((terms d b i).2/2)) 0) 0:=
    HasDerivAt.fun_sum (u:=univ) (fun i _=> ((EqTerm_deriv _ (Hq i)).differentiableAt.hasDerivAt).const_mul _)
  have HH:= (HP.mul HS).deriv
  change deriv (E d b) 0=_ at HH
  rw [HH,E_zero d b hd hd2 hb,neg_zero,cpow_zero,one_mul]
  simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.add_re,Complex.cpow_zero,one_mul]
  rw [sum_adamchik d b hd hd2 hb]
  have Elog:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  rw [Elog,Complex.ofReal_re]
  ring

theorem integral_log_product (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    (∫ t in Ioi (0:ℝ),R d b t/t)+w0 d*Real.eulerMascheroniConstant=
    -Real.log 2*w0 d-∑ i:Fin 26,(terms d b i).1*Real.log (barnesG ((terms d b i).2/2)):=by
  have HM:=derivative_real (R d b) (w0 d) (R_mellin_diff d b hd hd2 hb 0 (by norm_num))
  change HasDerivAt (M d b) _ 0 at HM
  have Hsame:M d b =ᶠ[𝓝 (0:ℂ)] E d b:=by
    filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) (show -1<(0:ℂ).re by norm_num),isOpen_ne.mem_nhds (show (0:ℂ)≠1 by norm_num),isOpen_ne.mem_nhds (show (0:ℂ)≠2 by norm_num)] with z hz h1 h2
    exact M_eq_E d b hd hd2 hb z hz h1 h2
  have H:deriv (M d b) 0=deriv (E d b) 0:=Filter.EventuallyEq.deriv_eq Hsame
  rw [HM.deriv] at H
  have HR:=congrArg Complex.re H
  rw [Complex.ofReal_re,E_derivative d b hd hd2 hb] at HR
  exact HR

#print axioms M_zero
#print axioms E_zero
#print axioms E_derivative
#print axioms integral_log_product
end Hilbert18BarnesLogProduct
