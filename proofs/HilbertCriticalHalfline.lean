import HilbertCriticalReciprocalConvolution
import HilbertHalflineExpInverse
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalHalfline
open HilbertHalflinePoint HilbertReciprocalConvolution HilbertReciprocalCoercivity HilbertKernelRegularity OneSidedConvolution LogEmbeddingHalfline CoerciveCompression HilbertHalflineExpChange HilbertKernelFourier HilbertExpClipMultiplication HilbertExpClipRatio HilbertExpWeightSmall HilbertYoungBound LogEmbeddingStrong HilbertHalflineExpInverse HilbertExpUnclipL2 HilbertClippedExpInverse HilbertCriticalReciprocalConvolution HilbertCriticalCoercivity HilbertCriticalKernel
set_option maxHeartbeats 1500000
theorem Khalf_ae_crit (α : ℝ)  (hα : 1/2≤α) (x : H) :
    ⇑(Khalf 0 α hα x)=ᵐ[volume]fun t=>x t+(Ici (0:ℝ)).indicator
      (fun t=>∫ u in Ici (0:ℝ),kernel 0 (t-u)*x u) t := by
  let y:=posProj x
  have Hconv : ∀ t:ℝ,OneSidedConvolution.conv (kernel 0) (⇑y) t=∫ u in Ici (0:ℝ),kernel 0 (t-u)*x u := by
    intro t
    rw [conv_apply]
    have H:=integral_sub_left_eq_self (fun u=>kernel 0 u*y (t-u)) volume t
    rw [← H]
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [posProj_ae x] with u hu
    rw [show t-(t-u)=u by ring]
    change kernel 0 (t-u)*y u=_
    rw [show y u=(Ici (0:ℝ)).indicator (⇑x) u from hu]
    by_cases h:u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  unfold Khalf extended
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply]
  filter_upwards [posProj_ae (LogEmbeddingFunctional.slim α hα (m 0) y),slim_m_ae_crit α hα y,
    posProj_ae x,Lp.coeFn_add (posProj (LogEmbeddingFunctional.slim α hα (m 0) y)) x,
    Lp.coeFn_sub (posProj (LogEmbeddingFunctional.slim α hα (m 0) y)+x) y] with t h1 h2 h3 h4 h5
  rw [h5]
  simp only [Pi.sub_apply]
  rw [h4]
  simp only [Pi.add_apply]
  rw [h1]
  change (Ici (0:ℝ)).indicator (⇑(LogEmbeddingFunctional.slim α hα (m 0) y)) t+x t-y t=_
  by_cases h:t∈Ici (0:ℝ)
  · simp only [Set.indicator_of_mem h] at h3 ⊢
    rw [h2,Hconv,h3]
    ring
  · simp only [Set.indicator_of_notMem h] at h3 ⊢
    rw [show y t=0 from h3]
    ring


theorem change_pointwise_crit (α δ L : ℝ)  (hα : 1/2≤α) (hδ : 0≤δ) (hL : 0≤L)
    (hp : Integrable (p 0 δ)) (B : ℝ) (hB : 0≤B) (hpb : ∀ t,p 0 δ t≤B) (x : H) :
    ∀ᵐ t ∂volume, |changeOp 0 α δ L hα hδ hL x t|≤HilbertYoungBound.conv (p 0 δ) (fun u=>|x u|) t := by
  let y:=J δ L hδ hL x
  let f:=Khalf 0 α hα y
  have Iy (t:ℝ) : Integrable (fun u=>kernel 0 (t-u)*y u) :=
    memLp_one_iff_integrable.mp ((Lp.memLp y).mul' (kernel_row_memLp_crit t) (r:=1))
  have Ix (t:ℝ) : Integrable (fun u=>kernel 0 (t-u)*x u) :=
    memLp_one_iff_integrable.mp ((Lp.memLp x).mul' (kernel_row_memLp_crit t) (r:=1))
  have hp2 : MemLp (p 0 δ) 2 volume := by
    rw [memLp_two_iff_integrable_sq hp.aestronglyMeasurable]
    simpa [pow_two] using hp.bdd_mul hp.aestronglyMeasurable ⟨B,fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (p_nonneg 0 δ t hδ)];exact hpb t⟩
  have Ip (t:ℝ) : Integrable (fun u=>p 0 δ (t-u)*|x u|) :=
    memLp_one_iff_integrable.mp ((Lp.memLp x).norm.mul' (OneSidedConvolution.memLp_translate hp2 t) (r:=1))
  unfold changeOp
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  filter_upwards [Lp.coeFn_sub (W δ L hδ hL f) (Khalf 0 α hα x),
    W_ae δ L hδ hL f,Khalf_ae_crit α hα y,Khalf_ae_crit α hα x,J_ae δ L hδ hL x] with t hz hw hf hx hy
  change |(W δ L hδ hL f-Khalf 0 α hα x) t|≤_
  rw [hz,Pi.sub_apply,hw]
  change |weight δ L t*f t-Khalf 0 α hα x t|≤_
  rw [show f t=y t+(Ici (0:ℝ)).indicator (fun s=>∫ u in Ici (0:ℝ),kernel 0 (s-u)*y u) t from hf,hx]
  have Hdiag : weight δ L t*y t=x t := by
    rw [show y t=recip δ L t*x t from hy]
    unfold weight recip
    rw [← mul_assoc,← Real.exp_add,show δ*clip L t+ -δ*clip L t=0 by ring,Real.exp_zero,one_mul]
  have Hmajor : 0≤HilbertYoungBound.conv (p 0 δ) (fun u=>|x u|) t := by
    unfold HilbertYoungBound.conv
    exact integral_nonneg (fun u=>mul_nonneg (p_nonneg 0 δ u hδ) (abs_nonneg _))
  by_cases ht:t∈Ici (0:ℝ)
  · simp only [Set.indicator_of_mem ht]
    rw [show weight δ L t*(y t+∫ u in Ici (0:ℝ),kernel 0 (t-u)*y u)-
      (x t+∫ u in Ici (0:ℝ),kernel 0 (t-u)*x u)=
      weight δ L t*(∫ u in Ici (0:ℝ),kernel 0 (t-u)*y u)-∫ u in Ici (0:ℝ),kernel 0 (t-u)*x u by linarith [Hdiag]]
    rw [← integral_const_mul,← integral_sub ((Iy t).const_mul _).integrableOn (Ix t).integrableOn,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have HB : (∫ u in Ici (0:ℝ),‖weight δ L t*(kernel 0 (t-u)*y u)-kernel 0 (t-u)*x u‖)≤
      ∫ u in Ici (0:ℝ),p 0 δ (t-u)*|x u| := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _)) (Ip t).integrableOn
      filter_upwards [ae_restrict_of_ae (J_ae δ L hδ hL x)] with u hu
      change y u=recip δ L u*x u at hu
      rw [hu,show weight δ L t*(kernel 0 (t-u)*(recip δ L u*x u))-kernel 0 (t-u)*x u=
        (weight δ L t*recip δ L u-1)*kernel 0 (t-u)*x u by ring]
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      unfold p
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ratio_bound δ L t u hδ) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
    refine HB.trans ?_
    have HC := setIntegral_le_integral (s:=Ici (0:ℝ)) (Ip t) (ae_of_all _ (fun u=>mul_nonneg (p_nonneg 0 δ _ hδ) (abs_nonneg _)))
    refine HC.trans_eq ?_
    unfold HilbertYoungBound.conv
    rw [← integral_sub_left_eq_self (fun u=>p 0 δ u*|x (t-u)|) volume t]
    apply integral_congr_ae
    filter_upwards with u
    rw [show t-(t-u)=u by ring]
  · simp only [Set.indicator_of_notMem ht,add_zero,Hdiag,sub_self,abs_zero]
    exact Hmajor


theorem change_norm_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ M>0,∀ δ (hδ : δ∈Icc (0:ℝ) (1/8)),∀ L (hL : 0≤L),
      ‖changeOp 0 α δ L hα hδ.1 hL‖≤M*δ := by
  obtain ⟨C,hC,HK⟩:=kernel_bound_crit (1/4) (by norm_num) (by norm_num)
  obtain ⟨M,hM,HM⟩:=weight_change (kernel 0) (kernel_continuous 0).aestronglyMeasurable (1/4) C (by norm_num) hC.le HK
  refine ⟨M,hM,?_⟩
  intro δ hδ L hL
  have Hd : δ∈Icc (0:ℝ) ((1/4)/2) := ⟨hδ.1,by linarith [hδ.2]⟩
  have Hp := HM δ Hd
  let A:=changeOp 0 α δ L hα hδ.1 hL
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM.le hδ.1)
  intro x
  have H := dominated_L2 (p 0 δ) (⇑x) (⇑(A x)) Hp.1 (fun _=>p_nonneg 0 δ _ hδ.1)
    C hC.le (p_bounded 0 δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le HK)
    (Lp.memLp x) (Lp.memLp (A x)) (change_pointwise_crit α δ L hα hδ.1 hL Hp.1 C hC.le
      (p_bounded 0 δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le HK) x)
  rw [← L2_norm_sq,← L2_norm_sq] at H
  have Hi : 0≤∫ u:ℝ,p 0 δ u := integral_nonneg (fun _=>p_nonneg 0 δ _ hδ.1)
  have Hsq := pow_le_pow_left₀ Hi Hp.2 2
  have H' := H.trans (mul_le_mul_of_nonneg_right Hsq (sq_nonneg ‖x‖))
  nlinarith [norm_nonneg (A x),mul_nonneg (mul_nonneg hM.le hδ.1) (norm_nonneg x)]


theorem exp_inverse_crit (α η : ℝ)  (hα : 1/2≤α) (hη : 0<η) :
    ∃ δ>0,δ<η ∧ δ≤1/8 ∧ ∀ u:H,
      MemLp (fun t=>Real.exp (δ*max 0 t)*u t) 2 volume →
      MemLp (fun t=>Real.exp (δ*max 0 t)*(Ring.inverse (Khalf 0 α hα) u) t) 2 volume := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  obtain ⟨M,hM,HM⟩:=change_norm_crit α hα
  let δ:=min (η/2) (min (1/8) (c/(2*M)))
  have hd : 0<δ := by dsimp [δ];positivity
  have hη' : δ<η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : δ≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ≤c/(2*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hη',hd1,?_⟩
  intro u hu
  let K:=Khalf 0 α hα
  let V:=Ring.inverse K
  let z:=V u
  have hK : IsUnit K := coercive_unit K c hc Hhalf
  have hV : ‖V‖≤c⁻¹ := inverse_bound K c hc Hhalf
  have hz : K z=u := by
    have H := congrArg (fun T:H→L[ℝ] H=>T u) (Ring.mul_inverse_cancel K hK)
    exact H
  apply unclip_mem δ hd.le z (2*c⁻¹*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) (by positivity)
  intro L hL
  have Hsmall : ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤1/(2*c⁻¹) := by
    have H := HM δ ⟨hd.le,hd1⟩ L hL
    change ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤M*δ at H
    refine H.trans ?_
    have h := (mul_le_mul_of_nonneg_left hd2 hM.le)
    have E : M*(c/(2*M))=1/(2*c⁻¹) := by field_simp [hM.ne',hc.ne']
    exact h.trans_eq E
  have H := clipped_solution K V (W δ L hd.le hL) (J δ L hd.le hL) c⁻¹ (by positivity)
    (Ring.inverse_mul_cancel K hK) (JW δ L hd.le hL) hV Hsmall z u hz
  exact H.trans (mul_le_mul_of_nonneg_left (W_norm_le δ L hd.le hL u hu) (by positivity))

#print axioms Khalf_ae_crit
#print axioms change_pointwise_crit
#print axioms change_norm_crit
#print axioms exp_inverse_crit
end HilbertCriticalHalfline
