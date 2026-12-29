import Hilbert18HurwitzComplexAnalytic
import Hilbert18HurwitzSecondIdentity
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18HurwitzComplexReal
open Hilbert18HurwitzComplexKernel Hilbert18HurwitzComplexAnalytic
set_option maxHeartbeats 1000000

theorem F_real(q t:ℝ):F (q:ℂ) t=(HilbertHurwitzKernel.F q t:ℂ):=by
  unfold F den HilbertHurwitzKernel.F
  push_cast
  simp [← Complex.ofReal_exp]

theorem R1_real(q t:ℝ):R1 (q:ℂ) t=(HilbertHurwitzKernel.R q t:ℂ):=by
  unfold R1 HilbertHurwitzKernel.R u0
  rw [F_real]
  split_ifs <;> push_cast <;> ring

theorem R2_real(q t:ℝ):R2 (q:ℂ) t=(Hilbert18HurwitzSecondKernel.R2 q t:ℂ):=by
  unfold R2 Hilbert18HurwitzSecondKernel.R2 u0 u1 Hilbert18HurwitzSecondKernel.u0 Hilbert18HurwitzSecondKernel.u1
  rw [F_real]
  split_ifs <;> push_cast <;> ring

theorem LG_real(q:ℝ)(hq:0<q):LG (q:ℂ)=(Real.log (Real.Gamma q):ℂ):=by
  unfold LG I1 u0
  simp_rw [R1_real,← Complex.ofReal_div]
  rw [integral_complex_ofReal,HilbertHurwitzKernel.reg_integral q hq]
  push_cast
  ring

theorem N2_derivative_identity(q:ℝ)(hq:0<q):
    deriv (Hilbert18HurwitzSecondMellin.N2 q) (-1)=deriv (Hilbert18HurwitzExtended.Z q) (-1)-deriv riemannZeta (-1):=by
  have H:(Hilbert18HurwitzSecondMellin.N2 q)=ᶠ[𝓝 (-1:ℂ)](fun s=>Hilbert18HurwitzExtended.Z q s-riemannZeta s):=by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (show (-2:ℝ)<(-1:ℂ).re by norm_num)), eventually_ne_nhds (show (-1:ℂ)≠1 by norm_num)] with s hs hn
    exact Hilbert18HurwitzSecondIdentity.N2_identity q hq s hs hn
  rw [H.deriv_eq]
  exact deriv_sub (Hilbert18BarnesReal.Z_diff q hq _ (by norm_num)) (differentiableAt_riemannZeta (by norm_num))

theorem I2_eq_mellin(q:ℝ):I2 (q:ℂ)=mellin (fun t=>(Hilbert18HurwitzSecondKernel.R2 q t:ℂ)) (-1):=by
  unfold I2
  rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,HilbertMellinNormalizedReal.mellin_real]
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [R2_real,← Complex.ofReal_pow,← Complex.ofReal_div]
  congr 1
  have E:(-1:ℝ)-1= -2:=by norm_num
  rw [E,Real.rpow_neg ht.le,Real.rpow_two]
  ring

theorem LB_real(q:ℝ)(hq:0<q):LB (q:ℂ)=(Hilbert18BarnesReal.barnesLog q:ℂ):=by
  unfold LB
  rw [LG_real q hq,I2_eq_mellin]
  have H:=Hilbert18HurwitzSecondMellin.N2_deriv_neg_one q hq
  rw [N2_derivative_identity q hq] at H
  -- The difference of Hurwitz and Riemann zeta derivatives is real by the Mellin formula.
  rw [show (-1:ℂ)=((-1:ℝ):ℂ) by norm_num,HilbertMellinNormalizedReal.mellin_real] at H ⊢
  unfold Hilbert18BarnesReal.barnesLog u0 u1 Hilbert18HurwitzSecondKernel.u0 Hilbert18HurwitzSecondKernel.u1 at *
  have HR:=congrArg Complex.re H
  simp [← Complex.ofReal_pow] at HR
  push_cast
  apply Complex.ext <;> simp [← Complex.ofReal_pow] <;> ring_nf at HR ⊢ <;> linarith only [HR]
#print axioms F_real
#print axioms R1_real
#print axioms R2_real
#print axioms LG_real
#print axioms N2_derivative_identity
#print axioms I2_eq_mellin
#print axioms LB_real
end Hilbert18HurwitzComplexReal
