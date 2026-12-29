import HilbertPivotInput
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory
open scoped Topology
namespace HilbertHalflineFTC
set_option maxHeartbeats 1000000

theorem derivative_pair (p p1:ℝ→ℝ) (δ D:ℝ) (hδ:0<δ) (hD:0≤D)
    (hP:∀ t≥0,|p t|≤D*Real.exp (-δ*t) ∧ |p1 t|≤D*Real.exp (-δ*t))
    (hderiv:∀ t≥0,HasDerivWithinAt p (p1 t) (Ici 0) t)
    (hc1:ContinuousOn p1 (Ici 0)) :
    (∫ t in Ici (0:ℝ),p1 t*p t)= -(p 0)^2/2 := by
  let f:=fun t=>p t^2/2
  let g:=fun t=>p1 t*p t
  have hcont : ContinuousOn p (Ici 0):=fun t ht=>(hderiv t ht).continuousWithinAt
  have hg : ContinuousOn g (Ici 0):=hc1.mul hcont
  have hgint : IntegrableOn g (Ioi 0) := by
    have H := (integrableOn_exp_mul_Ioi (show -(2*δ)<0 by linarith) 0).const_mul (D^2)
    apply H.mono' ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    dsimp [g]
    rw [abs_mul]
    refine (mul_le_mul (hP t ht.le).2 (hP t ht.le).1 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(2*δ)*t=(-δ*t)+(-δ*t) by ring,Real.exp_add]
    ring
  have hf0 : ContinuousWithinAt f (Ici 0) 0 := ((hcont.pow 2).div_const 2) 0 (by norm_num)
  have hf1 (t:ℝ) (ht:t∈Ioi (0:ℝ)) : HasDerivAt f (g t) t := by
    have H := (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)
    convert (H.pow 2).div_const 2 using 1
    ring
  have Hexp : Tendsto (fun t:ℝ=>D*Real.exp (-δ*t)) atTop (𝓝 0) := by
    have H : Tendsto (fun t:ℝ=> -δ*t) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -δ<0))
    simpa using (Real.tendsto_exp_atBot.comp H).const_mul D
  have HP : Tendsto p atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ Hexp
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [Real.norm_eq_abs] using (hP t ht).1
  have Hf : Tendsto f atTop (𝓝 0) := by simpa [f] using (HP.pow 2).div_const (2:ℝ)
  rw [integral_Ici_eq_integral_Ioi]
  change (∫ t in Ioi (0:ℝ),g t)=_
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hf0 hf1 hgint Hf]
  unfold f
  ring

#print axioms derivative_pair
end HilbertHalflineFTC
