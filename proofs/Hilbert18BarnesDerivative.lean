import Hilbert18BarnesZeta
import Hilbert18BarnesMellin
open Complex Set Filter MeasureTheory Finset
open scoped Topology
namespace Hilbert18BarnesDerivative
open Hilbert18BarnesZeta Hilbert18BarnesReal Hilbert18HurwitzExtended Hilbert18BarnesTerms Hilbert18BarnesMellin Hilbert18BarnesKernel HilbertClosedConstantMellinTerms
set_option maxHeartbeats 1600000

theorem E_real (d b s:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(hs:2<s):
    E d b (s:ℂ)=(((∫ t in Ioi (0:ℝ),t^(s-1)*F d b t)/Real.Gamma s:ℝ):ℂ):=by
  rw [F_mellin d b s hd hd2 hb hs]
  unfold E EqTerm
  have hΓ:Real.Gamma s≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show Real.Gamma s * (2:ℝ)^(-s) * (∑ i:Fin 26,(terms d b i).1*(S ((terms d b i).2/2) (s-1)+(1-(terms d b i).2/2)*S ((terms d b i).2/2) s))/Real.Gamma s=
    (2:ℝ)^(-s)*(∑ i:Fin 26,(terms d b i).1*(S ((terms d b i).2/2) (s-1)+(1-(terms d b i).2/2)*S ((terms d b i).2/2) s)) by field_simp [hΓ]]
  have Hq(i:Fin 26):0<(terms d b i).2/2:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  have H(i:Fin 26) (r:ℝ)(hr:1<r):
      Z ((terms d b i).2/2) (r:ℂ)=(S ((terms d b i).2/2) r:ℂ):=Z_series_real _ _ (Hq i) hr
  rw [← ofReal_one,← ofReal_sub] 
  simp_rw [H _ (s-1) (by linarith),H _ s (by linarith)]
  push_cast
  rw [ofReal_cpow (by norm_num:0≤(2:ℝ))]
  push_cast
  rfl

theorem EqTerm_deriv (q:ℝ)(hq:0<q):
    HasDerivAt (EqTerm q) (deriv (Hilbert18HurwitzExtended.Z q) (-1)+(1-(q:ℂ))*deriv (Hilbert18HurwitzExtended.Z q) 0) 0:=by
  have HA:HasDerivAt (Hilbert18HurwitzExtended.Z q) (deriv (Hilbert18HurwitzExtended.Z q) (-1)) ((fun s:ℂ=>s-1) 0):=by simpa using (Z_diff q hq (-1) (by norm_num)).hasDerivAt
  have HB:=HA.comp 0 ((hasDerivAt_id (0:ℂ)).sub_const 1)
  have HC:= (Z_diff q hq 0 (by norm_num)).hasDerivAt.const_mul (1-(q:ℂ))
  convert HB.add HC using 1 <;> simp

theorem sum_adamchik (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    (∑ i:Fin 26,((terms d b i).1:ℂ)*(deriv (EqTerm ((terms d b i).2/2)) 0)).re
      =-∑ i:Fin 26,(terms d b i).1*Real.log (barnesG ((terms d b i).2/2)):=by
  have Hq(i:Fin 26):0<(terms d b i).2/2:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have H(i:Fin 26): (deriv (EqTerm ((terms d b i).2/2)) 0).re=
      (deriv riemannZeta (-1)).re-Real.log (barnesG ((terms d b i).2/2))+((terms d b i).2/2-1)*Real.log (2*Real.pi)/2:=by
    rw [(EqTerm_deriv _ (Hq i)).deriv]
    simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_self,zero_mul,sub_zero]
    exact adamchik_real _ (Hq i)
  simp_rw [H]
  have H0:=coefficients_cancel d b
  have H1:=moments_cancel d b
  have H2:∑ i:Fin 26,(terms d b i).1*((terms d b i).2/2-1)=0:=by
    simp only [mul_sub,← mul_div_assoc,mul_one,Finset.sum_sub_distrib,← Finset.sum_div,H1,H0]
    norm_num
  calc
    _ = (∑ i:Fin 26,(terms d b i).1)*(deriv riemannZeta (-1)).re-
       (∑ i:Fin 26,(terms d b i).1*Real.log (barnesG ((terms d b i).2/2)))+
       (∑ i:Fin 26,(terms d b i).1*((terms d b i).2/2-1))*(Real.log (2*Real.pi)/2):=by
        simp_rw [Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = _:=by rw [H0,H2];ring

#print axioms E_real
#print axioms EqTerm_deriv
#print axioms sum_adamchik
end Hilbert18BarnesDerivative
