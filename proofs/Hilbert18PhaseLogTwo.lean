import Hilbert18PhaseScale
import Hilbert18PhaseGammaRatio
open Filter Set MeasureTheory Complex
open scoped Topology
namespace Hilbert18PhaseLogTwo
open Hilbert18PhaseScale Hilbert18PhaseKernel Hilbert18PhaseGammaRatio HilbertStatement PositiveHilbertFactor
set_option maxHeartbeats 1500000

theorem v_sin_integrable (a:ℝ):IntegrableOn (fun t:ℝ=>v a t*Real.sin (a*t)) (Ioi 0) := by
  apply Integrable.mono' (v_integrable a).abs ((v_measurable a).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a*t)) (abs_nonneg (v a t))

theorem cutoff_eq (a ε:ℝ) (hε:0<ε):
    (∫ t in Ioi ε,v a t*Real.sin (a*t))-(∫ t in Ioi ε,kernel a t)=
    ∫ t in ε..2*ε,singular a t := by
  have V:IntegrableOn (fun t=>v a t*Real.sin (a*t)) (Ioi ε):=(v_sin_integrable a).mono_set (Ioi_subset_Ioi hε.le)
  have K:IntegrableOn (kernel a) (Ioi ε):=(kernel_integrable a).mono_set (Ioi_subset_Ioi hε.le)
  have S:=singular_integrable_above a ε hε
  have S2:=singular_integrable_above a (2*ε) (by positivity)
  have C:IntegrableOn (fun t=>singular a (2*t)) (Ioi ε):=(integrableOn_Ioi_comp_mul_left_iff (singular a) ε (by norm_num:0<(2:ℝ))).mpr S2
  have E:(fun t=>v a t*Real.sin (a*t)) =ᵐ[volume.restrict (Ioi ε)] fun t=>kernel a t+singular a t-2*singular a (2*t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact scale_pointwise a t (hε.trans ht)
  rw [integral_congr_ae E]
  have KS:IntegrableOn (fun t=>kernel a t+singular a t) (Ioi ε):=K.add S
  rw [integral_sub KS (C.const_mul 2),integral_add K S,integral_const_mul]
  rw [integral_comp_mul_left_Ioi (singular a) ε (by norm_num:0<(2:ℝ))]
  simp only [smul_eq_mul]
  have Hdiff:Ioi ε \ Ioi (2*ε)=Ioc ε (2*ε):=by ext t;simp [not_lt]
  have Hsub:Ioi (2*ε)⊆Ioi ε:=Ioi_subset_Ioi (by linarith)
  have H := integral_diff (μ:=volume) measurableSet_Ioi S Hsub
  rw [Hdiff] at H
  rw [intervalIntegral.integral_of_le (by linarith : ε≤2*ε),H]
  ring

theorem scaled_integral_limit (a:ℝ):
    Tendsto (fun ε:ℝ=>∫ t in ε..2*ε,singular a t) (𝓝[>] 0) (𝓝 (a*Real.log 2)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have H := (Metric.tendsto_nhds.mp (singular_limit a)) (δ/2) (by positivity)
  obtain ⟨η,hη,Hη⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<η/2 from div_pos hη (by norm_num))] with ε hε
  have E : (∫ t in ε..2*ε,singular a t)=∫ s in (1:ℝ)..2,ε*singular a (ε*s) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.mul_integral_comp_mul_left,mul_one,mul_comm ε 2]
  rw [E,Real.dist_eq]
  have Ha:(∫ s in (1:ℝ)..2,a/s)=a*Real.log 2:=by
    simp_rw [div_eq_mul_inv,intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos (by norm_num) (by norm_num),div_one]
  rw [← Ha]
  have H1:IntervalIntegrable (fun s:ℝ=>ε*singular a (ε*s)) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    unfold singular
    apply continuousOn_const.mul
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro s hs
    have hp:0<ε*s:=mul_pos hε.1 (by linarith [hs.1])
    exact mul_ne_zero hp.ne' (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)).ne')
  have H2:IntervalIntegrable (fun s:ℝ=>a/s) volume 1 2:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_const.div continuousOn_id (fun s hs=>by linarith [hs.1])
  rw [← intervalIntegral.integral_sub H1 H2]
  have Hbound(s:ℝ)(hs:s∈Set.uIoc (1:ℝ) 2):‖ε*singular a (ε*s)-a/s‖≤δ/2:=by
    rw [uIoc_of_le (by norm_num)] at hs
    have hsp:0<s:=by linarith [hs.1]
    have hxs:ε*s∈Ioo 0 η:=⟨mul_pos hε.1 hsp, by have Hε:ε<η/2:=hε.2;linarith [mul_le_mul_of_nonneg_left hs.2 hε.1.le]⟩
    have Hs:dist (ε*s*singular a (ε*s)) a<δ/2:=Hη hxs
    rw [Real.dist_eq] at Hs
    rw [Real.norm_eq_abs,show ε*singular a (ε*s)-a/s=(ε*s*singular a (ε*s)-a)/s by field_simp [hsp.ne'] <;> ring,abs_div,abs_of_pos hsp]
    exact (div_le_div_of_nonneg_right Hs.le hsp.le).trans (div_le_self (by positivity) hs.1.le)
  have R := intervalIntegral.norm_integral_le_of_norm_le_const Hbound
  norm_num at R
  exact (show |∫ s in (1:ℝ)..2,ε*singular a (ε*s)-a/s|≤δ/2 by simpa [Real.norm_eq_abs] using R).trans_lt (by linarith)

theorem cutoff_limit (f:ℝ→ℝ) (hf:IntegrableOn f (Ioi 0)):
    Tendsto (fun n:ℕ=>∫ t in Ioi (1/((n:ℝ)+1)),f t) atTop (𝓝 (∫ t in Ioi (0:ℝ),f t)) := by
  let s:=fun n:ℕ=>Ioi (1/((n:ℝ)+1))
  have Hmono:Monotone s:=by
    intro i j hij
    exact Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
  have HE:⋃ n,s n=Ioi 0:=by
    ext t
    simp only [mem_iUnion,s,mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      exact (by positivity : 0<1/((n:ℝ)+1)).trans hn
    · intro ht
      obtain ⟨n,hn⟩:=exists_nat_gt (1/t)
      refine ⟨n,(div_lt_iff₀ (by positivity)).mpr ?_⟩
      have H:1<t*(n:ℝ):=by rwa [div_lt_iff₀ ht,mul_comm] at hn
      nlinarith
  have H:=tendsto_setIntegral_of_monotone (s:=s) (fun _=>measurableSet_Ioi) Hmono (by rwa [HE])
  rw [HE] at H
  exact H

theorem phase_scale_identity (a:ℝ):
    (∫ t in Ioi (0:ℝ),v a t*Real.sin (a*t))=(∫ t in Ioi (0:ℝ),kernel a t)+a*Real.log 2 := by
  have H1:=(cutoff_limit _ (v_sin_integrable a)).sub (cutoff_limit _ (kernel_integrable a))
  have Hseq:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n=>show 1/((n:ℝ)+1)∈Ioi (0:ℝ) from mem_Ioi.mpr (by positivity))⟩
    simpa [one_div] using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have H2 := (scaled_integral_limit a).comp Hseq
  have H3:=H2.congr (fun n:ℕ=>(cutoff_eq a (1/((n:ℝ)+1)) (by positivity)).symm)
  exact (sub_eq_iff_eq_add.mp (tendsto_nhds_unique H1 H3)).trans (by ring)

#print axioms v_sin_integrable
#print axioms cutoff_eq
#print axioms scaled_integral_limit
#print axioms cutoff_limit
#print axioms phase_scale_identity
end Hilbert18PhaseLogTwo
