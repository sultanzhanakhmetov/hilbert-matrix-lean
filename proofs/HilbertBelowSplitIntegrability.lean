import HilbertBelowLinearU
import HilbertBelowKernelSplit
import HilbertBelowAbelLimit
import HilbertBelowOffDiagonalMoment
import HilbertBelowLinearTrace
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowSplitIntegrability
open HilbertBelowScalarIntegrals HilbertBelowKernelSplit HilbertBelowKernel HilbertBelowKernelDecay HilbertBelowIntegrable HilbertBelowAbelLimit HilbertBelowOffDiagonalMoment TraceGammaIntegral
set_option maxHeartbeats 1500000

theorem u_bound (d t:ℝ) (hd:0<d) (ht:0<t):
    |u d t|≤|d-1/2| *Real.exp (-(min d (1/2))*t):=by
  by_cases h:d≤1/2
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),show u d t=-frullani d (1/2) t by unfold u;rw [frullani_swap] <;> rfl,
      abs_neg,abs_of_nonneg (frullani_nonneg h ht)]
    exact (frullani_bound h ht).trans_eq (by ring)
  · have h':1/2≤d:=le_of_not_ge h
    rw [min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h'),u,abs_of_nonneg (frullani_nonneg h' ht)]
    exact frullani_bound h' ht

theorem vD_bound (d:ℝ) (hd:0<d) (hd1:d<1):
    ∃ C>0,∀ t>0,|vD d t|≤C*Real.exp (-(min d (1/2))*t):=by
  obtain ⟨C,hC,H⟩:=w_bound d hd hd1
  refine ⟨C+|d-1/2|,by positivity,?_⟩
  intro t ht
  rw [show vD d t=w d t-u d t by rw [split_w d t ht];ring]
  exact (abs_sub _ _).trans ((add_le_add (H t ht.le) (u_bound d t hd ht)).trans_eq (by ring))

theorem vD_measurable (d:ℝ):Measurable (vD d):=by
  unfold vD
  apply Measurable.ite (measurableSet_singleton (0:ℝ)) measurable_const
  fun_prop

theorem u_measurable (d:ℝ):Measurable (u d):=by unfold u frullani;fun_prop

theorem vD_integrable (d:ℝ) (hd:0<d) (hd1:d<1):IntegrableOn (vD d) (Ioi 0):=by
  have HI:IntegrableOn (fun t=>w d t-u d t) (Ioi 0):=(w_integrable_half d hd hd1).sub (frullani_integrable_signed _ _ (by norm_num) hd)
  apply HI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [split_w d t ht]
  ring

theorem weighted_product_integrable (k l:ℝ→ℝ) (hk:Measurable k) (hl:Measurable l)
    (η A B:ℝ) (hη:0<η) (hA:0≤A) (hB:0≤B)
    (Hk:∀ t>0,|k t|≤A*Real.exp (-η*t)) (Hl:∀ t>0,|l t|≤B*Real.exp (-η*t)):
    IntegrableOn (fun t=>t*k t*l t) (Ioi 0):=by
  have HI:IntegrableOn (fun t:ℝ=>A*B*(t*Real.exp (-(2*η)*t))) (Ioi 0):=
    (TanhTransform.linear_exp_integrable (2*η) (by positivity)).const_mul _
  apply HI.mono' ((measurable_id.mul hk).mul hl).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ht
  simp only [id_eq]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp]
  have H:=mul_le_mul (mul_le_mul_of_nonneg_left (Hk t hp) hp.le) (Hl t hp) (abs_nonneg _) (by positivity)
  refine H.trans_eq ?_
  rw [show -(2*η)*t=(-η*t)+(-η*t) by ring,Real.exp_add]
  ring

theorem Lw_integrable (d:ℝ) (hd:0<d) (hd1:d<1):
    IntegrableOn (LIntegrand d) (Ioi 0):=by
  obtain ⟨M,hM,HL⟩:=w_lipschitz d
  apply (dom_integrable d M hd hd1).mono'
  · have H:Measurable (fun t:ℝ=>if t<1 then w0 d/t else 0):=Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
    exact (((w_measurable d).div (by fun_prop)).sub H).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    have H:=((rem_limit d t ht).abs)
    apply le_of_tendsto H
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num:(1/2:ℝ)<1)),self_mem_nhdsWithin] with r hr0 hr
    exact rem_bound d M r t hM HL hr0.le hr ht

#print axioms u_bound
#print axioms vD_bound
#print axioms vD_integrable
#print axioms weighted_product_integrable
#print axioms Lw_integrable
end HilbertBelowSplitIntegrability
