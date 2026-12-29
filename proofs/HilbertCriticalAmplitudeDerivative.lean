import HilbertCriticalGammaDerivative
open Filter Set Complex
open scoped Topology
namespace HilbertCriticalAmplitudeDerivative
open HilbertCriticalRegularAmplitude HilbertCriticalGammaDerivative
set_option maxHeartbeats 1500000

theorem gamma_line_log_deriv (b k:ℝ) (hb:0<b) :
    HasDerivAt (fun t:ℝ=>Complex.Gamma ((b:ℂ)+(k*t:ℝ)*I))
      (Complex.Gamma (b:ℂ)*(ψ b:ℂ)*(k:ℂ)*I) 0 := by
  have H:=gamma_line_zero b k hb
  convert H using 1
  rw [Complex.Gamma_ofReal]
  unfold ψ
  push_cast
  have hp:Real.Gamma b≠0:=(Real.Gamma_pos_of_pos hb).ne'
  field_simp [Complex.ofReal_ne_zero.mpr hp]

theorem A_deriv_zero (α:ℝ) (hα:1/2<α) :
    deriv (A α) 0=(G α:ℂ)*((4*Real.log 2-ψ (α-1/2):ℝ):ℂ)*I := by
  let b:=α-1/2
  have hb:0<b:=by dsimp [b];linarith
  have H1:=gamma_line_log_deriv 1 2 (by norm_num)
  have H2:=gamma_line_log_deriv (1/2) 1 (by norm_num)
  have H3:=gamma_line_log_deriv b 1 hb
  norm_num only [Complex.ofReal_one,Complex.ofReal_ofNat,Complex.Gamma_one,mul_one,one_mul] at H1 H2 H3
  have HG:Gamma (1/2:ℂ)=(Real.sqrt Real.pi:ℂ):=by
    rw [Gamma_one_half_eq,Real.sqrt_eq_rpow,show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;ring,← ofReal_cpow Real.pi_pos.le]
  have hG:Gamma (1/2:ℂ)≠0:=Gamma_ne_zero_of_re_pos (by norm_num)
  have hbG:Gamma (b:ℂ)≠0:=Gamma_ne_zero_of_re_pos (by simpa using hb)
  have H2' : HasDerivAt (fun t:ℝ=>Gamma (1/2+(t:ℂ)*I))
      (Gamma (1/2:ℂ)*(ψ (1/2):ℂ)*I) 0 := by
    simpa using H2
  have H1' : HasDerivAt (fun t:ℝ=>Gamma (1+((2*t:ℝ):ℂ)*I))
      ((ψ 1:ℂ)*2*I) 0 := by simpa using H1
  have HD:= (H1'.const_mul (Gamma (α:ℂ))).div ((H2'.pow 2).mul H3) (by simpa using mul_ne_zero (pow_ne_zero 2 hG) hbG)
  have Hdiff : HasDerivAt (A α) ((G α:ℂ)*((4*Real.log 2-ψ b:ℝ):ℂ)*I) 0 := by
    convert HD using 1
    simp only [Pi.mul_apply,Pi.pow_apply,zero_mul,ofReal_zero,add_zero,Gamma_one,mul_one,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have Hgid : (G α:ℂ)=Gamma (α:ℂ)/(Gamma (1/2:ℂ)^2*Gamma (b:ℂ)) := by
      rw [← A_zero]
      simp [A,b]
    rw [Hgid,show 4*Real.log 2-ψ b=2*ψ 1-2*ψ (1/2)-ψ b by linarith [digamma_half_relation]]
    push_cast
    field_simp [hG,hbG]
    <;> ring <;> simp [Gamma_one]
  exact Hdiff.deriv

#print axioms gamma_line_log_deriv
#print axioms A_deriv_zero
end HilbertCriticalAmplitudeDerivative
