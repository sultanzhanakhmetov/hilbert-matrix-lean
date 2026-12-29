import Hilbert18Statement
import Hilbert18EigenExpansion
open Hilbert18Statement
namespace Hilbert18OrdinaryPhase

theorem theta_one(a:ℝ):theta 1 a=3*a*Real.log 2+2*gammaPhase 1 a-3*gammaPhase (1/2) a-Real.pi/2:=by
  unfold theta
  norm_num
  ring

theorem ordinary_rule(n:ℕ)(hn:0<n)(a:ℝ)(k:ℕ):
    (a*Real.log (n:ℝ)+theta 1 a=((k:ℝ)-1/2)*Real.pi) ↔
    a*Real.log (8*(n:ℝ))+2*gammaPhase 1 a-3*gammaPhase (1/2) a=(k:ℝ)*Real.pi:=by
  rw [theta_one,Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')]
  have H8:Real.log 8=3*Real.log 2:=by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
  rw [H8]
  constructor <;> intro H <;> linarith

#print axioms theta_one
#print axioms ordinary_rule
end Hilbert18OrdinaryPhase
