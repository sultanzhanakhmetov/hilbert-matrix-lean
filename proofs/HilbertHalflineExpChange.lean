import HilbertHalflinePoint
import HilbertExpClipRatio
import HilbertExpWeightSmall
import HilbertYoungBound
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflineExpChange
open HilbertHalflinePoint HilbertReciprocalConvolution HilbertReciprocalCoercivity
  HilbertKernelFourier HilbertKernelRegularity HilbertExpClipMultiplication HilbertExpClipRatio
  HilbertExpWeightSmall HilbertYoungBound LogEmbeddingStrong
set_option maxHeartbeats 1500000

noncomputable def p (a δ t : ℝ) := |kernel a t| *(Real.exp (δ*|t|)-1)

theorem p_nonneg (a δ t : ℝ) (hδ : 0≤δ) : 0≤p a δ t :=
  mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

theorem p_bounded (a δ r C : ℝ) (hδ : 0≤δ) (hr : 0<r) (hrδ : δ≤r/2) (hC : 0≤C)
    (HK : ∀ t,|kernel a t|≤C*Real.exp (-r*|t|)) (t : ℝ) : p a δ t≤C := by
  unfold p
  have E : Real.exp (-r*|t|)*Real.exp (δ*|t|)≤1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by have HH := mul_le_mul_of_nonneg_right hrδ (abs_nonneg t); have HH2 := mul_nonneg hr.le (abs_nonneg t); linarith)
  calc
    _ ≤ |kernel a t| *Real.exp (δ*|t|) := mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (abs_nonneg _)
    _ ≤ (C*Real.exp (-r*|t|))*Real.exp (δ*|t|) := mul_le_mul_of_nonneg_right (HK t) (Real.exp_nonneg _)
    _ ≤ C := by rw [mul_assoc];exact mul_le_of_le_one_right hC E

noncomputable def changeOp (a α δ L : ℝ) (hα : 1/2≤α) (hδ : 0≤δ) (hL : 0≤L) : H→L[ℝ] H :=
  W δ L hδ hL*Khalf a α hα*J δ L hδ hL-Khalf a α hα

theorem change_pointwise (a α δ L : ℝ) (ha : 0<a) (hα : 1/2≤α) (hδ : 0≤δ) (hL : 0≤L)
    (hp : Integrable (p a δ)) (B : ℝ) (hB : 0≤B) (hpb : ∀ t,p a δ t≤B) (x : H) :
    ∀ᵐ t ∂volume, |changeOp a α δ L hα hδ hL x t|≤HilbertYoungBound.conv (p a δ) (fun u=>|x u|) t := by
  let y:=J δ L hδ hL x
  let f:=Khalf a α hα y
  have Iy (t:ℝ) : Integrable (fun u=>kernel a (t-u)*y u) :=
    memLp_one_iff_integrable.mp ((Lp.memLp y).mul' (kernel_row_memLp a ha t) (r:=1))
  have Ix (t:ℝ) : Integrable (fun u=>kernel a (t-u)*x u) :=
    memLp_one_iff_integrable.mp ((Lp.memLp x).mul' (kernel_row_memLp a ha t) (r:=1))
  have hp2 : MemLp (p a δ) 2 volume := by
    rw [memLp_two_iff_integrable_sq hp.aestronglyMeasurable]
    simpa [pow_two] using hp.bdd_mul hp.aestronglyMeasurable ⟨B,fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (p_nonneg a δ t hδ)];exact hpb t⟩
  have Ip (t:ℝ) : Integrable (fun u=>p a δ (t-u)*|x u|) :=
    memLp_one_iff_integrable.mp ((Lp.memLp x).norm.mul' (OneSidedConvolution.memLp_translate hp2 t) (r:=1))
  unfold changeOp
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  filter_upwards [Lp.coeFn_sub (W δ L hδ hL f) (Khalf a α hα x),
    W_ae δ L hδ hL f,Khalf_ae a α ha hα y,Khalf_ae a α ha hα x,J_ae δ L hδ hL x] with t hz hw hf hx hy
  change |(W δ L hδ hL f-Khalf a α hα x) t|≤_
  rw [hz,Pi.sub_apply,hw]
  change |weight δ L t*f t-Khalf a α hα x t|≤_
  rw [show f t=y t+(Ici (0:ℝ)).indicator (fun s=>∫ u in Ici (0:ℝ),kernel a (s-u)*y u) t from hf,hx]
  have Hdiag : weight δ L t*y t=x t := by
    rw [show y t=recip δ L t*x t from hy]
    unfold weight recip
    rw [← mul_assoc,← Real.exp_add,show δ*clip L t+ -δ*clip L t=0 by ring,Real.exp_zero,one_mul]
  have Hmajor : 0≤HilbertYoungBound.conv (p a δ) (fun u=>|x u|) t := by
    unfold HilbertYoungBound.conv
    exact integral_nonneg (fun u=>mul_nonneg (p_nonneg a δ u hδ) (abs_nonneg _))
  by_cases ht:t∈Ici (0:ℝ)
  · simp only [Set.indicator_of_mem ht]
    rw [show weight δ L t*(y t+∫ u in Ici (0:ℝ),kernel a (t-u)*y u)-
      (x t+∫ u in Ici (0:ℝ),kernel a (t-u)*x u)=
      weight δ L t*(∫ u in Ici (0:ℝ),kernel a (t-u)*y u)-∫ u in Ici (0:ℝ),kernel a (t-u)*x u by linarith [Hdiag]]
    rw [← integral_const_mul,← integral_sub ((Iy t).const_mul _).integrableOn (Ix t).integrableOn,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have HB : (∫ u in Ici (0:ℝ),‖weight δ L t*(kernel a (t-u)*y u)-kernel a (t-u)*x u‖)≤
      ∫ u in Ici (0:ℝ),p a δ (t-u)*|x u| := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>norm_nonneg _)) (Ip t).integrableOn
      filter_upwards [ae_restrict_of_ae (J_ae δ L hδ hL x)] with u hu
      change y u=recip δ L u*x u at hu
      rw [hu,show weight δ L t*(kernel a (t-u)*(recip δ L u*x u))-kernel a (t-u)*x u=
        (weight δ L t*recip δ L u-1)*kernel a (t-u)*x u by ring]
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      unfold p
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ratio_bound δ L t u hδ) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
    refine HB.trans ?_
    have HC := setIntegral_le_integral (s:=Ici (0:ℝ)) (Ip t) (ae_of_all _ (fun u=>mul_nonneg (p_nonneg a δ _ hδ) (abs_nonneg _)))
    refine HC.trans_eq ?_
    unfold HilbertYoungBound.conv
    rw [← integral_sub_left_eq_self (fun u=>p a δ u*|x (t-u)|) volume t]
    apply integral_congr_ae
    filter_upwards with u
    rw [show t-(t-u)=u by ring]
  · simp only [Set.indicator_of_notMem ht,add_zero,Hdiag,sub_self,abs_zero]
    exact Hmajor

theorem change_norm (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ M>0,∀ δ (hδ : δ∈Icc (0:ℝ) (1/8)),∀ L (hL : 0≤L),
      ‖changeOp a α δ L hα hδ.1 hL‖≤M*δ := by
  obtain ⟨C,hC,HK⟩:=kernel_bound a (1/4) ha (by norm_num) (by norm_num)
  obtain ⟨M,hM,HM⟩:=weight_change (kernel a) (kernel_continuous a).aestronglyMeasurable (1/4) C (by norm_num) hC.le HK
  refine ⟨M,hM,?_⟩
  intro δ hδ L hL
  have Hd : δ∈Icc (0:ℝ) ((1/4)/2) := ⟨hδ.1,by linarith [hδ.2]⟩
  have Hp := HM δ Hd
  let A:=changeOp a α δ L hα hδ.1 hL
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM.le hδ.1)
  intro x
  have H := dominated_L2 (p a δ) (⇑x) (⇑(A x)) Hp.1 (fun _=>p_nonneg a δ _ hδ.1)
    C hC.le (p_bounded a δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le HK)
    (Lp.memLp x) (Lp.memLp (A x)) (change_pointwise a α δ L ha hα hδ.1 hL Hp.1 C hC.le
      (p_bounded a δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le HK) x)
  rw [← L2_norm_sq,← L2_norm_sq] at H
  have Hi : 0≤∫ u:ℝ,p a δ u := integral_nonneg (fun _=>p_nonneg a δ _ hδ.1)
  have Hsq := pow_le_pow_left₀ Hi Hp.2 2
  have H' := H.trans (mul_le_mul_of_nonneg_right Hsq (sq_nonneg ‖x‖))
  nlinarith [norm_nonneg (A x),mul_nonneg (mul_nonneg hM.le hδ.1) (norm_nonneg x)]

#print axioms change_pointwise
#print axioms change_norm
end HilbertHalflineExpChange
