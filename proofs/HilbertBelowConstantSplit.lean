import HilbertBelowSplitIntegrability
import HilbertBelowMain
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowConstantSplit
open HilbertBelowScalarIntegrals HilbertBelowKernelSplit HilbertBelowKernel HilbertBelowSplitIntegrability HilbertBelowLinearU HilbertBelowAbelNormalized HilbertBelowAbelLimit HilbertBelowLinearTrace HilbertBelowOffDiagonalMoment HilbertBelowMain HilbertBelowSymbol TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def v0D (d:ℝ):ℝ:=1/8-d^2/2
noncomputable def regD (d t:ℝ):ℝ:=vD d t/(2*Real.sinh (t/2))-(if t<1 then v0D d/t else 0)
noncomputable def QD (d:ℝ):ℝ:=(1/2)*(∫ t in Ioi (0:ℝ),t*(vD d t)^2)
noncomputable def JD (d b:ℝ):ℝ:=∫ t in Ioi (0:ℝ),vD d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))
noncomputable def cross (d:ℝ):ℝ:=∫ t in Ioi (0:ℝ),t*vD d t*u d t

theorem shift_integrable (k:ℝ→ℝ) (hk:Measurable k) (hi:IntegrableOn k (Ioi 0)) (b:ℝ) (hb:0≤b):
    IntegrableOn (fun t=>k t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))) (Ioi 0):=by
  have hm:Measurable (fun t=>k t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))):=
    (hk.mul (by fun_prop)).div (by fun_prop)
  apply (hi.abs.mul_const (2*(b+1))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [show k t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))=k t*((Real.exp (-b*t)-1)/(1-Real.exp (-t))) by ring,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (HilbertStatement.shift_kernel_bound b t hb ht) (abs_nonneg _)

theorem J_split (d b:ℝ) (hd:0<d) (hd1:d<1) (hb:0≤b):
    J d b=JD d b+Real.log (Real.Gamma (1/2+b)*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (d+b))) := by
  unfold J JD
  have E:(fun t=>w d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)))=ᵐ[volume.restrict (Ioi 0)] fun t=>vD d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))+u d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [split_w d t ht];ring
  rw [integral_congr_ae E,integral_add (shift_integrable _ (vD_measurable d) (vD_integrable d hd hd1) b hb)
    (shift_integrable _ (u_measurable d) (frullani_integrable_signed _ _ (by norm_num) hd) b hb),Ju_identity d b hd hb]

theorem reg_split (d:ℝ) (hd:0<d) (hd1:d<1):
    (∫ t in Ioi (0:ℝ), LIntegrand d t)=(∫ t in Ioi (0:ℝ),regD d t)+(∫ t in Ioi (0:ℝ),reg d t):=by
  have E:(LIntegrand d)=ᵐ[volume.restrict (Ioi 0)] fun t=>regD d t+reg d t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold LIntegrand regD reg v0D
    rw [split_w d t ht,v0_split]
    by_cases h:t<1 <;> simp [h] <;> ring
  have H1:=Lw_integrable d hd hd1
  have H2:=reg_integrable d hd
  have H3:IntegrableOn (regD d) (Ioi 0):=by
    apply (H1.sub H2).congr
    filter_upwards [E] with t ht
    rw [Pi.sub_apply,ht]
    ring
  rw [integral_congr_ae E,integral_add H3 H2]

theorem Q_split (d:ℝ) (hd:0<d) (hd1:d<1):
    Qw d=QD d+(1/2:ℝ)*Real.log ((1/2+d)^2/(2*d))+cross d:=by
  obtain ⟨M,hM,HM⟩:=vD_bound d hd hd1
  let η:=min d (1/2)
  have hη:0<η:=lt_min hd (by norm_num)
  have Hu:=u_bound d
  have HI:=weighted_product_integrable (vD d) (vD d) (vD_measurable d) (vD_measurable d) η M M hη hM.le hM.le HM HM
  have HJ:=weighted_product_integrable (u d) (u d) (u_measurable d) (u_measurable d) η |d-1/2| |d-1/2| hη (abs_nonneg _) (abs_nonneg _) (fun t ht=>u_bound d t hd ht) (fun t ht=>u_bound d t hd ht)
  have HK:=weighted_product_integrable (vD d) (u d) (vD_measurable d) (u_measurable d) η M |d-1/2| hη hM.le (abs_nonneg _) HM (fun t ht=>u_bound d t hd ht)
  have E:(fun t=>t*w d t^2)=ᵐ[volume.restrict (Ioi 0)] fun t=>t*(vD d t*vD d t)+t*(u d t*u d t)+2*(t*vD d t*u d t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [split_w d t ht];ring
  unfold Qw QD cross
  rw [integral_congr_ae E]
  have HII:IntegrableOn (fun t=>t*(vD d t*vD d t)) (Ioi 0):=by simpa [mul_assoc] using HI
  have HJJ:IntegrableOn (fun t=>t*(u d t*u d t)) (Ioi 0):=by simpa [mul_assoc] using HJ
  have H12:IntegrableOn (fun t=>t*(vD d t*vD d t)+t*(u d t*u d t)) (Ioi 0):=HII.add HJJ
  rw [integral_add H12 (HK.const_mul 2),integral_add HII HJJ,integral_const_mul]
  simp_rw [← pow_two]
  rw [← Qu_identity d hd]
  ring

#print axioms shift_integrable
#print axioms J_split
#print axioms reg_split
#print axioms Q_split
end HilbertBelowConstantSplit
