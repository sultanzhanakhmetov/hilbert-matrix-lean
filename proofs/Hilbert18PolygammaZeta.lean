import Hilbert18PolygammaDerivative
import HilbertHurwitzAtZero
open Complex Set Filter
namespace Hilbert18PolygammaZeta
open Hilbert18PolygammaDerivative Hilbert18PolygammaSeries HilbertHurwitzAtZero HilbertHurwitzDuplication HilbertZetaPoleCleared HilbertCriticalRegularAmplitude
set_option maxHeartbeats 800000

noncomputable def ζ3 : ℝ := (riemannZeta 3).re

theorem S3_rS (q:ℝ)(hq:0<q):S3 q=2*rS q 3:=by
  unfold S3 g3 rS
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
  ring

theorem psi2_one:deriv (deriv ψ) 1= -2*ζ3:=by
  rw [psi_second 1 (by norm_num),S3_rS 1 (by norm_num)]
  have H:=rS_eq 1 3 (by norm_num) (by norm_num) (by norm_num)
  rw [param_one] at H
  have Hr:=congrArg Complex.re H
  norm_num at Hr
  unfold ζ3
  linarith

theorem psi2_half:deriv (deriv ψ) (1/2)= -14*ζ3:=by
  rw [psi_second (1/2) (by norm_num),S3_rS (1/2) (by norm_num)]
  have H:=rS_eq (1/2) 3 (by norm_num) (by norm_num) (by norm_num)
  rw [half_eq _ (by norm_num)] at H
  have E:(2:ℂ)^((3:ℝ):ℂ)-1=7:=by norm_num [← cpow_natCast]
  rw [E] at H
  have Hr:=congrArg Complex.re H
  simp at Hr
  unfold ζ3
  linarith

#print axioms S3_rS
#print axioms psi2_one
#print axioms psi2_half
end Hilbert18PolygammaZeta
