import HilbertBelowKernelDecay
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowIntegrable
open HilbertBelowKernel HilbertBelowKernelDecay
set_option maxHeartbeats 1500000

theorem w_measurable (d:ℝ):Measurable (w d):=(w_contDiff d).continuous.measurable

theorem w_integrable_half (d:ℝ) (hd:0<d) (hd1:d<1):IntegrableOn (w d) (Ioi 0):=by
  obtain ⟨C,hC,H⟩:=w_bound d hd hd1
  let η:=min d (1/2)
  have hη:0<η:=lt_min hd (by norm_num)
  have HM:IntegrableOn (fun t:ℝ=>C*Real.exp (-η*t)) (Ioi 0):=
    (integrableOn_exp_mul_Ioi (show -η<0 by linarith) 0).const_mul C
  apply HM.mono' (w_measurable d).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact H t ht.le

theorem tw_integrable (d:ℝ) (hd:0<d) (hd1:d<1):IntegrableOn (fun t=>t*w d t) (Ioi 0):=by
  obtain ⟨C,hC,H⟩:=w_bound d hd hd1
  let η:=min d (1/2)
  have hη:0<η:=lt_min hd (by norm_num)
  have HM:IntegrableOn (fun t:ℝ=>C*(t*Real.exp (-η*t))) (Ioi 0):=
    (TanhTransform.linear_exp_integrable η hη).const_mul C
  apply HM.mono' (measurable_id.mul (w_measurable d)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left (H t ht.le) ht.le).trans_eq (by dsimp [η,id];ring)

theorem even_integrable {f : ℝ → ℝ} (he : ∀ x, f (-x)=f x)
    (hf : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hi : IntegrableOn f (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,he,neg_preimage,neg_Iic,neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hf
  have H := integrableOn_union.mpr ⟨hi,hf⟩
  rwa [Iic_union_Ioi,integrableOn_univ] at H

theorem w_integrable (d:ℝ) (hd:0<d) (hd1:d<1):Integrable (w d):=
  even_integrable (w_even d) (w_integrable_half d hd hd1)

#print axioms w_measurable
#print axioms w_integrable_half
#print axioms tw_integrable
#print axioms w_integrable
end HilbertBelowIntegrable
