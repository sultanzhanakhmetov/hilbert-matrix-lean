import HilbertRegularBetaBound

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRegularBetaIdentity
open HilbertRegularBetaBound HilbertBetaMoments HilbertIncompleteBetaAsymptotic
set_option maxHeartbeats 1000000

theorem regDerivative (u d : ℂ) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x : ℝ => (x:ℂ)^d*(G u x-1))
      (d*R u d x-u*betaWeight (d+1) u x) x := by
  have U : HasDerivAt (fun y : ℂ => y ^ d) (d * (x : ℂ) ^ (d - 1)) ↑x := by
    have H := @HasDerivAt.cpow_const _ _ _ d (hasDerivAt_id (x : ℂ)) (Or.inl (by rw [id_eq,ofReal_re]; exact hx.1))
    simpa only [id_eq,mul_one] using H
  have V : HasDerivAt (fun y : ℂ => (1-y)^u-1) (-u*(1-(x:ℂ))^(u-1)) ↑x := by
    have A := @HasDerivAt.cpow_const _ _ _ u (hasDerivAt_id (1-(x:ℂ))) (Or.inl (by rw [id_eq,sub_re,one_re,ofReal_re]; linarith [hx.2]))
    simp only [id_eq,mul_one] at A
    have B : HasDerivAt (fun y : ℂ => 1-y) (-1) ↑x := (hasDerivAt_id (x:ℂ)).const_sub 1
    have H := (HasDerivAt.comp (x:ℂ) A B).sub_const 1
    convert H using 1
    ring
  have H := (U.mul V).comp_ofReal
  convert H using 1
  · rw [R_eq u d x hx.1]
    unfold betaWeight
    rw [add_sub_cancel_right]
    ring

theorem regularBeta_integral (u d : ℂ) (hu : 0<u.re) (hd : d.re=0) :
    d*(∫ x in Ioo (0:ℝ) 1,R u d x)=u*betaIntegral (d+1) u-1 := by
  have hd1 : 0<(d+1).re := by simp [hd]
  have hI : IntervalIntegrable (R u d) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1)]
    exact R_integrable u d hu hd
  have hB : IntervalIntegrable (betaWeight (d+1) u) volume 0 1 := betaIntegral_convergent hd1 hu
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1)
    (R_boundary u d hu hd) (regDerivative u d) ((hI.const_mul d).sub (hB.const_mul u))
  have hu0 : u≠0 := by intro E; rw [E,zero_re] at hu; exact lt_irrefl _ hu
  simp [G,hu0] at H
  rw [intervalIntegral.integral_sub (hI.const_mul d) (hB.const_mul u),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo] at H
  have HB : (∫ x in (0:ℝ)..1,betaWeight (d+1) u x)=betaIntegral (d+1) u := rfl
  rw [HB] at H
  linear_combination H

theorem regularBeta_gamma (u d : ℂ) (hu : 0<u.re) (hd : d.re=0) (hd0 : d≠0) :
    (∫ x in Ioo (0:ℝ) 1,R u d x)+betaIntegral (d+1) u+1/d =
      Gamma u*Gamma d/Gamma (u+d) := by
  have hd1 : 0<(d+1).re := by simp [hd]
  have H := regularBeta_integral u d hu hd
  have H' := beta_shift_imaginary u d hu hd hd0
  rw [betaIntegral_symm (d+1) u] at H'
  rw [← H']
  field_simp [hd0]
  linear_combination H

#print axioms regDerivative
#print axioms regularBeta_integral
#print axioms regularBeta_gamma
end HilbertRegularBetaIdentity
