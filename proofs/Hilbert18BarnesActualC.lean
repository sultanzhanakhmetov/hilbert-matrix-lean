import Hilbert18BarnesLogProduct
import Hilbert18BarnesAlgebra
import HilbertBelowConstantSplit
open Set Filter MeasureTheory Finset
namespace Hilbert18BarnesActualC
open Hilbert18BarnesLogProduct Hilbert18BarnesAlgebra Hilbert18BarnesReal Hilbert18BarnesBounds Hilbert18BarnesKernel HilbertBelowKernel HilbertBelowAbelLimit HilbertBelowAbelNormalized HilbertBelowMain HilbertBelowOffDiagonalMoment HilbertBelowConstantSplit HilbertBelowSplitIntegrability HilbertBelowIntegrable
set_option maxHeartbeats 500000

theorem integral_split (d b:ℝ)(hd:0<d)(hd1:d<1)(hb:0≤b):
    (∫ t in Ioi (0:ℝ),R d b t/t)=(∫ t in Ioi (0:ℝ),LIntegrand d t)+Qw d+HilbertBelowLinearTrace.J d b:=by
  have H1:=Lw_integrable d hd hd1
  have H2:IntegrableOn (fun t:ℝ=>1/2*(t*(w d t)^2)) (Ioi 0):=(Qw_integrable d hd hd1).const_mul _
  have H3:=shift_integrable _ (w_measurable d) (w_integrable_half d hd hd1) b hb
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),R d b t/t=
    LIntegrand d t+1/2*(t*(w d t)^2)+w d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    rw [R,F_identity d b t ht]
    unfold LIntegrand
    split_ifs <;> field_simp [ht.ne'] <;> ring
  have H12:IntegrableOn (fun t:ℝ=>LIntegrand d t+1/2*(t*(w d t)^2)) (Ioi 0):=H1.add H2
  rw [integral_congr_ae E,integral_add H12 H3,integral_add H1 H2,integral_const_mul]
  unfold Qw HilbertBelowLinearTrace.J
  rfl

theorem C_closed (d α:ℝ)(hd:0<d)(hd1:d<1)(hα:1/2≤α):
    C d α=Real.exp (coeffLog d (α-1/2)):=by
  let b:=α-1/2
  have hb:0≤b:=by dsimp [b];linarith
  have H:=integral_log_product d b hd (by linarith) hb
  rw [integral_split d b hd hd1 hb] at H
  simp_rw [barnesG,Real.log_exp] at H
  have hc:0<1-Real.cos (Real.pi*d):=sub_pos.mpr (HilbertBelowSymbolDerivative.cos_pi_lt_one d hd hd1)
  have H1:=closed_log_product d b hd (by linarith) hb hc
  unfold C
  congr 1
  unfold L HilbertBelowSymbol.f HilbertBelowSymbol.g
  rw [mul_zero,Real.cosh_zero,div_one]
  have E4:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [E4]
  have H2:w0 d=-3/8+d-d^2/2:=by unfold w0;ring
  rw [H2] at H ⊢
  dsimp [b] at H H1
  linarith only [H,H1]

#print axioms integral_split
#print axioms C_closed
end Hilbert18BarnesActualC
