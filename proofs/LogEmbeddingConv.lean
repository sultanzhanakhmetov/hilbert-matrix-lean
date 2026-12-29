import LogEmbeddingOperator
import LogFourierKernel
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingConv
open LogEmbeddingDominated LogEmbeddingOffDiagonal LogEmbeddingHilbert LogEmbeddingAverage
open LogEmbeddingOperator LogEmbeddingStrong
set_option maxHeartbeats 1000000

noncomputable def k (t u : ℝ) : ℝ := Real.exp (-|t-u|/2)

noncomputable def conv (f : ℝ→ℝ) (t : ℝ) : ℝ := ∫ u : ℝ, k t u*f u

theorem k_continuous : Continuous (fun p : ℝ×ℝ => k p.1 p.2) := by unfold k; fun_prop

theorem conv_measurable (f : ℝ→ℝ) (hf : Continuous f) : Measurable (conv f) := by
  have H' : StronglyMeasurable (fun p : ℝ×ℝ => k p.1 p.2*f p.2) :=
    (k_continuous.mul (hf.comp continuous_snd)).stronglyMeasurable
  exact H'.integral_prod_right'.measurable

theorem exp_distance_bound (t u R : ℝ) (hu : |u|≤R) :
    k t u≤Real.exp (R/2)*Real.exp (-|t|/2) := by
  unfold k
  rw [← Real.exp_add,Real.exp_le_exp]
  have H := abs_sub_le t u 0
  simp only [sub_zero] at H
  linarith

theorem integral_kernel_bound (F : ℝ→ℝ→ℝ) (f : ℝ→ℝ) (D R M : ℝ)
    (hD : 0≤D) (hR : 0≤R) (hM : 0≤M)
    (hF : ∀ t u, |F t u|≤D*k t u) (hf : ∀ u, |f u|≤M)
    (hs : ∀ u, R < |u|→f u=0) (t : ℝ) :
    |∫ u, F t u*f u|≤D*(2*R*M*Real.exp (R/2))*Real.exp (-|t|/2) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc (-R) R) (f:=fun u => F t u*f u)
    (fun u hu => by change F t u*f u=0; rw [hs u (lt_of_not_ge (fun h => hu (abs_le.mp h))),mul_zero])]
  have H := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (-R) R)
    (f:=fun u => F t u*f u) (C:=D*Real.exp (R/2)*Real.exp (-|t|/2)*M)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) (fun u hu => by
      rw [Real.norm_eq_abs,abs_mul]
      refine mul_le_mul ((hF t u).trans ?_) (hf u) (abs_nonneg _) (by positivity)
      have HH := mul_le_mul_of_nonneg_left (exp_distance_bound t u R (abs_le.mpr hu)) hD
      convert HH using 1 <;> ring)
  rw [Real.norm_eq_abs,Real.volume_real_Icc,max_eq_left (by linarith : 0≤R-(-R))] at H
  convert H using 1 <;> ring

noncomputable def Cb (R M : ℝ) : ℝ := 2*R*M*Real.exp (R/2)

theorem conv_bound (f : ℝ→ℝ) (R M : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hf : ∀ u, |f u|≤M) (hs : ∀ u, R < |u|→f u=0) (t : ℝ) :
    |conv f t|≤Cb R M*Real.exp (-|t|/2) := by
  have H := integral_kernel_bound k f 1 R M (by norm_num) hR hM
    (fun t u => by unfold k; rw [abs_of_pos (Real.exp_pos _),one_mul]) hf hs t
  simpa [conv,Cb] using H

theorem conv_memLp (f : ℝ→ℝ) (hf : Continuous f) (R M : ℝ)
    (hR : 0≤R) (hM : 0≤M) (HB : ∀ u, |f u|≤M) (hs : ∀ u, R < |u|→f u=0) :
    MemLp (conv f) 2 volume := by
  have Hm : AEStronglyMeasurable (conv f) volume := (conv_measurable f hf).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq Hm]
  have HI := (LogFourierKernel.exp_abs_integrable 1 (by norm_num)).const_mul ((Cb R M)^2)
  apply Integrable.mono' HI (Hm.aemeasurable.pow_const 2).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have H := pow_le_pow_left₀ (abs_nonneg _) (conv_bound f R M hR hM HB hs t) 2
  rw [sq_abs,mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-|t|/2)= -1*|t| by push_cast; ring] at H
  exact H

theorem kernel_integral_limit (α : ℝ) (ha : 1/2≤α) (f : ℝ→ℝ) (hf : Continuous f)
    (R M : ℝ) (hR : 0≤R) (hM : 0≤M) (HB : ∀ u, |f u|≤M) (hs : ∀ u, R < |u|→f u=0) (t : ℝ) :
    Tendsto (fun n => ∫ u, embedded α n t u*f u) atTop (𝓝 (conv f t)) := by
  let S := Icc (-R) R
  have Hzero (F : ℝ→ℝ) : (∫ u in S,F u*f u)=∫ u,F u*f u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by rw [hs u (lt_of_not_ge (fun h => hu (abs_le.mp h))),mul_zero])
  have Hm (n : ℕ) : AEStronglyMeasurable (fun u : ℝ => embedded α n t u*f u) (volume.restrict S) := by
    apply Measurable.aestronglyMeasurable
    exact ((embedded_measurable α n).comp (measurable_const.prodMk measurable_id)).mul hf.measurable
  have HDb (n : ℕ) : ∀ᵐ u : ℝ ∂volume.restrict S, ‖embedded α n t u*f u‖≤16*M := by
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_mul]
    have H := embedded_bound α ha n t u
    have Hk : Real.exp (-|t-u|/2)≤1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (t-u)])
    have H' : |embedded α n t u|≤16 := H.trans (by linarith)
    exact mul_le_mul H' (HB u) (abs_nonneg _) (by norm_num)
  have Hlim : ∀ᵐ u : ℝ ∂volume.restrict S, Tendsto (fun n => embedded α n t u*f u) atTop (𝓝 (k t u*f u)) := by
    filter_upwards with u
    exact (embedded_tendsto α ha t u).mul_const (f u)
  have HI : Integrable (fun _ : ℝ => 16*M) (volume.restrict S) :=
    integrableOn_const (C:=16*M) (hs:=by unfold S; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have H := tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun n u => embedded α n t u*f u) (f:=fun u => k t u*f u) (μ:=volume.restrict S)
    (fun _ => 16*M) (Eventually.of_forall Hm) (Eventually.of_forall HDb) HI Hlim
  simp_rw [Hzero] at H
  exact H

theorem K_compact (α : ℝ) (ha : 1/2≤α) (f : ℝ→ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hLp : MemLp f 2 volume) :
    ∃ hC : MemLp (conv f) 2 volume,
      Tendsto (fun n => K α ha n (hLp.toLp f)) atTop (𝓝 (hC.toLp (conv f))) := by
  obtain ⟨R,hR,M,hM,Hsupport,HB⟩ := compact_bounds f hf hc
  let q := hLp.toLp f
  let hC := conv_memLp f hf R M hR hM HB Hsupport
  let cq := hC.toLp (conv f)
  refine ⟨hC,?_⟩
  have Hae : ∀ᵐ t : ℝ ∂volume, ∀ n, (K α ha n q-cq : H) t=(∫ u, embedded α n t u*f u)-conv f t := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_sub (K α ha n q) cq,kernel_apply_ae α ha n q,hC.coeFn_toLp] with t h1 h2 h3
    rw [h1]
    change (K α ha n q) t-cq t=_
    rw [h2,h3]
    congr 1
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with u hu
    rw [hu]
  let B := (17*Cb R M)^2
  have HI : Integrable (fun t : ℝ => B*Real.exp (-1*|t|)) := (LogFourierKernel.exp_abs_integrable 1 (by norm_num)).const_mul B
  have HM (n : ℕ) : AEStronglyMeasurable (fun t : ℝ => ((K α ha n q-cq : H) t)^2) volume :=
    ((Lp.aestronglyMeasurable (K α ha n q-cq : H)).aemeasurable.pow_const _).aestronglyMeasurable
  have HDb (n : ℕ) : ∀ᵐ t : ℝ ∂volume, ‖((K α ha n q-cq : H) t)^2‖≤B*Real.exp (-1*|t|) := by
    filter_upwards [Hae] with t ht
    rw [ht n,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H1 := integral_kernel_bound (embedded α n) f 16 R M (by norm_num) hR hM (embedded_bound α ha n) HB Hsupport t
    have H2 := conv_bound f R M hR hM HB Hsupport t
    have HH : |(∫ u, embedded α n t u*f u)-conv f t|≤17*Cb R M*Real.exp (-|t|/2) :=
      (abs_sub _ _).trans (by unfold Cb at *; linarith)
    have HP := pow_le_pow_left₀ (abs_nonneg _) HH 2
    rw [sq_abs,mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-|t|/2)= -1*|t| by push_cast; ring] at HP
    exact HP
  have HDL : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n => ((K α ha n q-cq : H) t)^2) atTop (𝓝 0) := by
    filter_upwards [Hae] with t ht
    simp_rw [ht]
    simpa using ((kernel_integral_limit α ha f hf R M hR hM HB Hsupport t).sub_const (conv f t)).pow 2
  have HH := tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun n t => ((K α ha n q-cq : H) t)^2) (f:=fun _ => (0:ℝ)) (fun t => B*Real.exp (-1*|t|))
      (Eventually.of_forall HM) (Eventually.of_forall HDb) HI HDL
  simp only [integral_zero] at HH
  simp_rw [← L2_norm_sq] at HH
  have Hsqrt := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp HH
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun n => Real.sqrt (‖K α ha n q-cq‖^2)) atTop (𝓝 (Real.sqrt 0)) at Hsqrt
  simpa [Real.sqrt_sq_eq_abs,q,cq] using Hsqrt

#print axioms integral_kernel_bound
#print axioms conv_memLp
#print axioms kernel_integral_limit
#print axioms K_compact
end LogEmbeddingConv
