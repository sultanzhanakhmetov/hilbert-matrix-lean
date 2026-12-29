import HilbertRegularBetaDCT
import HilbertBetaModelSubstitution

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRegularBetaEuler
open HilbertRegularBetaDCT HilbertRegularBetaIdentity HilbertRegularBetaBound HilbertBetaMoments HilbertBetaModelSubstitution
set_option maxHeartbeats 1000000

theorem damping_model (v s : ℂ) (ε r : ℝ) (he : 0<ε) (hr : r∈Ioo (0:ℝ) 1) :
    (r:ℂ)^(v-s-1)*damping s ε r=model v s ε r := by
  let P := ε+(1-ε)*r
  have hP : 0<P := by dsimp [P]; nlinarith [mul_pos he (sub_pos.mpr hr.2),hr.1]
  have hrC : (r:ℂ)≠0 := ofReal_ne_zero.mpr hr.1.ne'
  have hPC : (P:ℂ)≠0 := ofReal_ne_zero.mpr hP.ne'
  have H : ((r/P:ℝ):ℂ)^s=(r:ℂ)^s*(P:ℂ)^(-s) := by
    rw [div_eq_mul_inv,ofReal_mul,mul_cpow_ofReal_nonneg hr.1.le (inv_nonneg.mpr hP.le),
      ofReal_inv,inv_cpow]
    · rw [cpow_neg]
    · rw [arg_ofReal_of_nonneg hP.le]; exact Real.pi_ne_zero.symm
  change (r:ℂ)^(v-s-1)*((r/P:ℝ):ℂ)^s=(r:ℂ)^(v-1)*(P:ℂ)^(-s)
  rw [H,← mul_assoc,← cpow_add _ _ hrC]
  congr 2
  ring

theorem regEuler_eq (u v s : ℂ) (ε r : ℝ) (he : 0<ε) (hr : r∈Ioo (0:ℝ) 1) :
    regKernel u (v-s) r*damping s ε r=
      ((1-(r:ℂ))^(u-1)-1)*model v s ε r := by
  rw [regKernel_eq u (v-s) r hr,mul_right_comm,damping_model v s ε r he hr]
  ring

theorem regEuler_limit (u v s : ℂ) (hu : 0<u.re) (hd : (v-s).re=0) (hd0 : v-s≠0) (hs : 0≤s.re) :
    Tendsto (fun ε => ∫ r in Ioo (0:ℝ) 1,((1-(r:ℂ))^(u-1)-1)*model v s ε r)
      (𝓝[>] (0:ℝ)) (𝓝 (Gamma u*Gamma (v-s)/Gamma (u+v-s)-1/(v-s))) := by
  have H := regKernel_limit u (v-s) s hu hd hs
  have hI := R_integrable u (v-s) hu hd
  have hB := betaWeight_integrable ((v-s)+1) u (by simp [hd]) hu
  have E : (∫ r in Ioo (0:ℝ) 1,regKernel u (v-s) r)=
      Gamma u*Gamma (v-s)/Gamma (u+v-s)-1/(v-s) := by
    unfold regKernel
    rw [integral_add hI hB,betaWeight_integral]
    have HE := regularBeta_gamma u (v-s) hu hd hd0
    rw [show u+(v-s)=u+v-s by ring] at HE
    linear_combination HE
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  exact regEuler_eq u v s ε r hε hr

#print axioms damping_model
#print axioms regEuler_eq
#print axioms regEuler_limit
end HilbertRegularBetaEuler
