import HilbertBetaModelLimit
import HilbertRegularBetaEuler
import HilbertPfaff

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertEulerConnection
open HilbertBetaModelSubstitution HilbertBetaModelLimit HilbertRegularBetaEuler HilbertBetaMoments HilbertEulerHypergeom HilbertPfaff HilbertBinomialPower
set_option maxHeartbeats 1000000

noncomputable def fullEuler (u v s : ℂ) (ε r : ℝ) : ℂ :=
    (1-(r:ℂ))^(u-1)*model v s ε r

theorem fullEuler_integrable (u v s : ℂ) (hu : 0<u.re) (hv : 0<v.re) (hs : 0≤s.re)
    (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    IntegrableOn (fullEuler u v s ε) (Ioo 0 1) := by
  have HI := (betaWeight_integrable v u hv hu).norm.const_mul (ε^(-s.re))
  apply Integrable.mono' HI
  · unfold fullEuler model
    fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
    have HP : ε≤ε+(1-ε)*r := by nlinarith [mul_nonneg (sub_nonneg.mpr he1.le) hr.1.le]
    have hP := he.trans_le HP
    unfold fullEuler model betaWeight
    simp only [norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos hP,neg_re]
    have H := Real.rpow_le_rpow_of_nonpos he HP (neg_nonpos.mpr hs)
    calc
      _ ≤ ‖(1-(r:ℂ))^(u-1)‖*(‖(r:ℂ)^(v-1)‖*ε^(-s.re)) := by gcongr
      _ = _ := by ring

theorem model_integrable (v s : ℂ) (hv : 0<v.re) (hs : 0≤s.re)
    (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    IntegrableOn (model v s ε) (Ioo 0 1) := by
  have E : fullEuler 1 v s ε=model v s ε := by
    funext r
    unfold fullEuler
    rw [sub_self,cpow_zero,one_mul]
  rw [← E]
  exact fullEuler_integrable 1 v s (by simp) hv hs ε he he1

theorem fullEuler_split (u v s : ℂ) (hu : 0<u.re) (hv : 0<v.re) (hs : 0≤s.re)
    (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (∫ r in Ioo (0:ℝ) 1,fullEuler u v s ε r)=
      (∫ r in Ioo (0:ℝ) 1,((1-(r:ℂ))^(u-1)-1)*model v s ε r)+
      (∫ r in Ioo (0:ℝ) 1,model v s ε r) := by
  have H1 := fullEuler_integrable u v s hu hv hs ε he he1
  have H2 := model_integrable v s hv hs ε he he1
  have E : (fun r : ℝ => ((1-(r:ℂ))^(u-1)-1)*model v s ε r) =
      fun r => fullEuler u v s ε r-model v s ε r := by
    funext r
    unfold fullEuler
    ring
  rw [E,integral_sub H1 H2,sub_add_cancel]

noncomputable def A (u v s : ℂ) := Gamma u*Gamma (v-s)/Gamma (u+v-s)
noncomputable def B (v s : ℂ) := Gamma v*Gamma (s-v)/Gamma s

theorem euler_connection_limit (u v s : ℂ) (hu : 0<u.re) (hv : 0<v.re)
    (hs : 0≤s.re) (hd : (v-s).re=0) (hd0 : v-s≠0) :
    Tendsto (fun ε : ℝ => (∫ r in Ioo (0:ℝ) 1,fullEuler u v s ε r)-
      (A u v s+B v s*(ε:ℂ)^(v-s))) (𝓝[>] 0) (𝓝 0) := by
  have hd' : (s-v).re=0 := by rw [show s-v=-(v-s) by ring,neg_re,hd,neg_zero]
  have hd0' : s-v≠0 := by exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd0))
  have H1 := regEuler_limit u v s hu hd hd0 hs
  have H2 := model_oscillating_limit v s hv hd' hd0'
  have H := (H1.sub_const (A u v s-1/(v-s))).add H2
  change Tendsto _ _ (𝓝 (Gamma u*Gamma (v-s)/Gamma (u+v-s)-1/(v-s)-
    (A u v s-1/(v-s))+0)) at H
  simp only [A,sub_self,zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he he1
  rw [fullEuler_split u v s hu hv hs ε he he1]
  unfold A B
  have E : 1/(s-v)= -(1/(v-s)) := by rw [show s-v=-(v-s) by ring,div_neg]
  rw [E]
  ring

theorem hypergeom_flip (u v s : ℂ) (hu : 0<u.re) (hv : 0<v.re) (hs : 0<s.re) (ε : ℝ)
    (he : 0<ε) (he1 : ε<1) :
    betaIntegral u v*ordinaryHypergeometric s u (u+v) ((1-ε:ℝ):ℂ)=
      ∫ r in Ioo (0:ℝ) 1,fullEuler u v s ε r := by
  have hZ : ‖((1-ε:ℝ):ℂ)‖<1 := by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-ε)]; linarith
  rw [euler_hypergeom s u v _ hs hu hv hZ,flip_Ioo_integral]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [betaWeight_flip]
  unfold powF betaWeight fullEuler model
  rw [show 1-((1-ε:ℝ):ℂ)*((1-r:ℝ):ℂ)=((ε+(1-ε)*r:ℝ):ℂ) by push_cast;ring]
  ring

#print axioms fullEuler_integrable
#print axioms fullEuler_split
#print axioms euler_connection_limit
#print axioms hypergeom_flip
end HilbertEulerConnection
