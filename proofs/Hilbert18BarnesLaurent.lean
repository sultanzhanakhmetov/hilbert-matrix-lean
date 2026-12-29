import Hilbert18BarnesConjugation
import Hilbert18CriticalData
open Complex Set Filter
open scoped Topology
namespace Hilbert18BarnesLaurent
open Hilbert18BarnesComplexCoeff Hilbert18BarnesImaginary Hilbert18BarnesConjugation Hilbert18BarnesStrip HilbertCriticalRegularAmplitude HilbertCriticalGammaDerivative
set_option maxHeartbeats 1600000

theorem even_deriv_zero(b:ℝ)(hb:0≤b):HasDerivAt (fun d=>evenC d b) 0 0:=by
  have HD:AnalyticAt ℂ (fun d=>evenC d b) 0:=evenC_analytic 0 b hb (by norm_num) (by norm_num) (S_slit 0 (by norm_num) (by norm_num))
  have E:(fun d:ℂ=>evenC (-d) b)=(fun d:ℂ=>evenC d b):=funext (fun d=>even_symmetry d b)
  let f:ℂ→ℂ:=fun d=>evenC d b
  have hf:HasDerivAt f (deriv f 0) 0:=HD.differentiableAt.hasDerivAt
  have Hn:HasDerivAt f (deriv f 0) ((fun d:ℂ=>-d) 0):=by simpa using hf
  have Hcomp:=Hn.comp 0 ((hasDerivAt_id (0:ℂ)).neg)
  have Hneg:HasDerivAt (fun d:ℂ=>evenC (-d) b) (-(deriv f 0)) 0:=by simpa [Function.comp_def,f,id] using Hcomp
  rw [E] at Hneg
  have H0:deriv f 0=0:=by have H:=hf.unique Hneg;linear_combination H/2
  simpa [H0,f] using hf

theorem gamma_shift_deriv(q:ℝ)(hq:0<q):
    HasDerivAt (fun d:ℂ=>Gamma ((q:ℂ)+d)) ((ψ q*Real.Gamma q:ℝ):ℂ) 0:=by
  have H:∀ n:ℕ,(q:ℂ)≠-n:=by intro n hn;have hh:=congrArg Complex.re hn;simp at hh;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have HG:HasDerivAt Gamma (deriv Gamma (q:ℂ)) (q:ℂ):=(Complex.differentiableAt_Gamma _ H).hasDerivAt
  have Hq:((fun d:ℂ=>(q:ℂ)+d) 0)=(q:ℂ):=by simp
  have H1:HasDerivAt Gamma (deriv Gamma (q:ℂ)) ((fun d:ℂ=>(q:ℂ)+d) 0):=by rw [Hq];exact HG
  have HH:=H1.comp 0 ((hasDerivAt_id (0:ℂ)).const_add (q:ℂ))
  rw [gamma_deriv_real q hq] at HH
  have E:ψ q*Real.Gamma q=deriv Real.Gamma q:=by unfold ψ;field_simp [(Real.Gamma_pos_of_pos hq).ne']
  rw [E]
  simpa [Function.comp_def] using HH

noncomputable def Kc(α:ℝ):ℂ:=evenC 0 (α-1/2)/((Real.pi:ℂ)*Gamma ((α-1/2:ℝ):ℂ))
noncomputable def Kh:ℂ:=evenC 0 0/(Real.pi:ℂ)
noncomputable def halfReg(d:ℂ):ℂ:=evenC d 0*Complex.exp (3*d*(Real.log 2:ℂ))*Gamma (1+d)*(Gamma (1/2+d))⁻¹^2

theorem halfReg_eq(d:ℂ)(hd:d≠0)(hg:Gamma d≠0):Cbarnes (1/2) d=halfReg d:=by
  unfold Cbarnes CregB halfReg
  norm_num
  have H:=Gamma_add_one d hd
  rw [add_comm 1 d,H]
  field_simp [hg,hd]
  <;> ring

-- Logarithmic derivatives at zero, without choosing a complex logarithm.
def LogD (f:ℂ→ℂ)(ℓ:ℂ):Prop:=HasDerivAt f (f 0*ℓ) 0

theorem logD_mul {f g:ℂ→ℂ}{a b:ℂ}(hf:LogD f a)(hg:LogD g b):LogD (fun z=>f z*g z) (a+b):=by
  unfold LogD at *
  convert hf.mul hg using 1 <;> ring

theorem logD_inv {f:ℂ→ℂ}{a:ℂ}(hf:LogD f a)(hn:f 0≠0):LogD (fun z=>(f z)⁻¹) (-a):=by
  unfold LogD at *
  convert hf.inv hn using 1
  field_simp [hn]
  <;> ring

theorem logD_sq {f:ℂ→ℂ}{a:ℂ}(hf:LogD f a):LogD (fun z=>(f z)^2) (2*a):=by
  unfold LogD at *
  convert hf.pow 2 using 1 <;> simp <;> ring

theorem gamma_logD(q:ℝ)(hq:0<q):LogD (fun d=>Gamma ((q:ℂ)+d)) (ψ q:ℂ):=by
  unfold LogD
  convert gamma_shift_deriv q hq using 1
  simp only [add_zero,Gamma_ofReal,Complex.ofReal_mul]
  ring

theorem exp_logD:LogD (fun d=>Complex.exp (3*d*(Real.log 2:ℂ))) (3*(Real.log 2:ℂ)):=by
  unfold LogD
  have H:=(((hasDerivAt_id (0:ℂ)).const_mul 3).mul_const (Real.log 2:ℂ)).cexp
  simpa [id] using H

theorem even_logD(b:ℝ)(hb:0≤b):LogD (fun d=>evenC d b) 0:=by
  unfold LogD
  simpa using even_deriv_zero b hb

theorem gamma_half_square:Gamma (1/2:ℂ)^2=(Real.pi:ℂ):=by
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Gamma_ofReal,Real.Gamma_one_half_eq,← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]

theorem CregB_zero(α:ℝ)(hα:1/2<α):CregB α 0=Kc α:=by
  unfold CregB Kc
  simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one,add_zero,Gamma_one,one_pow]
  rw [inv_pow,gamma_half_square]
  ring

theorem halfReg_zero:halfReg 0=Kh:=by
  unfold halfReg Kh
  simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one,add_zero,Gamma_one]
  rw [inv_pow,gamma_half_square]
  ring

theorem CregB_logD(α:ℝ)(hα:1/2<α):LogD (CregB α) ((7*Real.log 2-ψ (α-1/2):ℝ):ℂ):=by
  let b:=α-1/2
  have hb:0<b:=by dsimp [b];linarith
  have H1:=gamma_logD 1 (by norm_num)
  have Hh:=gamma_logD (1/2) (by norm_num)
  have Hb:=gamma_logD b hb
  have Hhi:=logD_inv Hh (by simp;exact Gamma_ne_zero_of_re_pos (by norm_num))
  have Hbi:=logD_inv Hb (by simp;exact Gamma_ne_zero_of_re_pos (by simpa using hb))
  have H:=logD_mul (logD_mul (logD_mul (logD_mul (even_logD b hb.le) exp_logD) (logD_sq H1)) (logD_sq Hhi)) Hbi
  simp only [Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_assoc] at H
  change LogD (CregB α) _ at H
  have E:(7*Real.log 2-ψ b:ℝ)=0+3*Real.log 2+2*ψ 1+2*(-ψ (1/2))+(-ψ b):=by linarith [digamma_half_relation]
  change LogD (CregB α) ((7*Real.log 2-ψ b:ℝ):ℂ)
  rw [E]
  push_cast
  exact H

theorem halfReg_logD:LogD halfReg ((7*Real.log 2+Real.eulerMascheroniConstant:ℝ):ℂ):=by
  have H1:=gamma_logD 1 (by norm_num)
  have Hh:=gamma_logD (1/2) (by norm_num)
  have Hhi:=logD_inv Hh (by simp;exact Gamma_ne_zero_of_re_pos (by norm_num))
  have H:=logD_mul (logD_mul (logD_mul (even_logD 0 (by norm_num)) exp_logD) H1) (logD_sq Hhi)
  simp only [Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,← mul_assoc] at H
  change LogD halfReg _ at H
  have E:(7*Real.log 2+Real.eulerMascheroniConstant:ℝ)=0+3*Real.log 2+ψ 1+2*(-ψ (1/2)):=by linarith [Hilbert18CriticalData.psi_one,digamma_half_relation]
  rw [E]
  push_cast
  exact H

theorem CregB_deriv(α:ℝ)(hα:1/2<α):
    HasDerivAt (CregB α) (Kc α*((7*Real.log 2-ψ (α-1/2):ℝ):ℂ)) 0:=by
  have H:=CregB_logD α hα
  unfold LogD at H
  rwa [CregB_zero α hα] at H

theorem halfReg_deriv:HasDerivAt halfReg (Kh*((7*Real.log 2+Real.eulerMascheroniConstant:ℝ):ℂ)) 0:=by
  have H:=halfReg_logD
  unfold LogD at H
  rwa [halfReg_zero] at H

#print axioms logD_mul
#print axioms logD_inv
#print axioms logD_sq
#print axioms gamma_logD
#print axioms exp_logD
#print axioms even_logD
#print axioms gamma_half_square
#print axioms CregB_zero
#print axioms halfReg_zero
#print axioms CregB_logD
#print axioms halfReg_logD
#print axioms CregB_deriv
#print axioms halfReg_deriv
#print axioms even_deriv_zero
#print axioms gamma_shift_deriv
#print axioms halfReg_eq
end Hilbert18BarnesLaurent
