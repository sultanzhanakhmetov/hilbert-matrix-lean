import Hilbert18UniformCoercivity
import Hilbert18UniformKernel
import HilbertCriticalExpUniform
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformExpInverse
open Hilbert18UniformKernel Hilbert18UniformCoercivity HilbertKernelRegularity HilbertCriticalKernel HilbertHalflineExpChange HilbertExpWeightSmall HilbertYoungBound HilbertPolyExpIntegrable HilbertCriticalHalfline HilbertHalflineExpInverse HilbertExpUnclipNorm HilbertExpClipMultiplication HilbertClippedExpInverse HilbertReciprocalCoercivity CoerciveCompression LogEmbeddingStrong
set_option maxHeartbeats 1500000

theorem kernel_even_nonneg (a t:ℝ) (ha:0≤a) : kernel a (-t)=kernel a t := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact kernel_even_crit t
  · exact kernel_even a t h

theorem kernel_abs_plus_nonneg (a t:ℝ) (ha:0≤a) : kernel a t=plus a |t| := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,kernel_plus a t h]
  · rw [abs_of_nonpos h,← kernel_plus a (-t) (by linarith),kernel_even_nonneg a t ha]

theorem kernel_bound_uniform (A r:ℝ) (hA:0≤A) (hr:0<r) (hr':r<1/2) :
    ∃ C>0,∀ a∈Icc 0 A,∀ t:ℝ,|kernel a t|≤C*Real.exp (-r*|t|) := by
  obtain ⟨C,hC,H⟩:=plus_deriv_decay_uniform A r hA hr hr' 0
  refine ⟨C,hC,?_⟩
  intro a ha t
  rw [kernel_abs_plus_nonneg a t ha.1]
  simpa only [iteratedDeriv_zero] using H a ha |t| (abs_nonneg t)

theorem weight_change_uniform (P:Set ℝ) (k : ℝ→ℝ→ℝ) (hk : ∀ a∈P,AEStronglyMeasurable (k a) volume) (r C : ℝ)
    (hr : 0<r) (hC : 0≤C) (Hk : ∀ a∈P,∀ t,|k a t|≤C*Real.exp (-r*|t|)) :
    ∃ M>0,∀ a∈P,∀ δ∈Icc (0:ℝ) (r/2),
    Integrable (fun t=>|k a t| *(Real.exp (δ*|t|)-1)) ∧
      (∫ t:ℝ,|k a t| *(Real.exp (δ*|t|)-1))≤M*δ := by
  let g := major 1 (r/2)
  have Hg := major_integrable 1 (r/2) (by positivity)
  have Hg0 : ∀ t,0≤g t := by intro t;unfold g major;positivity
  have Hgi : 0≤∫ t:ℝ,g t := integral_nonneg Hg0
  refine ⟨1+C*(∫ t:ℝ,g t),by positivity,?_⟩
  intro a ha δ hδ
  have hd : 0≤δ := hδ.1
  have hd' : δ≤r/2 := hδ.2
  let f:=fun t:ℝ=>|k a t| *(Real.exp (δ*|t|)-1)
  have Hf0 (t:ℝ) : 0≤f t := mul_nonneg (abs_nonneg _) (exp_sub_one_bound _ (by positivity)).1
  have Hpoint (t:ℝ) : f t≤(C*δ)*g t := by
    have H1 := (exp_sub_one_bound (δ*|t|) (by positivity)).2
    calc
      _ ≤ (C*Real.exp (-r*|t|))*(δ*|t| *Real.exp (δ*|t|)) :=
        mul_le_mul (Hk a ha t) H1 (exp_sub_one_bound _ (by positivity)).1 (by positivity)
      _ = C*δ*|t| *Real.exp ((δ-r)*|t|) := by rw [show (δ-r)*|t|=δ*|t|+(-r*|t|) by ring,Real.exp_add];ring
      _ ≤ C*δ*(1+|t|)*Real.exp (-(r/2)*|t|) := by
        have Hexp := Real.exp_le_exp.mpr (show (δ-r)*|t|≤-(r/2)*|t| by nlinarith [mul_le_mul_of_nonneg_right hd' (abs_nonneg t)])
        gcongr <;> linarith [abs_nonneg t]
      _ = _ := by simp [g,major];ring
  have HF : Integrable f := (Hg.const_mul (C*δ)).mono'
    ((hk a ha).norm.mul ((by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*|t|)-1)).aestronglyMeasurable)) (ae_of_all _ (fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Hf0 t)];exact Hpoint t))
  refine ⟨HF,?_⟩
  have HH := integral_mono HF (Hg.const_mul (C*δ)) Hpoint
  rw [integral_const_mul] at HH
  exact HH.trans (by nlinarith)

theorem change_pointwise_nonneg (a α δ L : ℝ) (ha:0≤a)  (hα : 1/2≤α) (hδ : 0≤δ) (hL : 0≤L)
    (hp : Integrable (p a δ)) (B : ℝ) (hB : 0≤B) (hpb : ∀ t,p a δ t≤B) (x : H) :
    ∀ᵐ t ∂volume, |changeOp a α δ L hα hδ hL x t|≤HilbertYoungBound.conv (p a δ) (fun u=>|x u|) t := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact change_pointwise_crit α δ L hα hδ hL hp B hB hpb x
  · exact change_pointwise a α δ L h hα hδ hL hp B hB hpb x

theorem change_norm_uniform (Pmax α : ℝ) (hmax:0≤Pmax)  (hα : 1/2≤α) :
    ∃ M>0,∀ a∈Icc 0 Pmax,∀ δ (hδ : δ∈Icc (0:ℝ) (1/8)),∀ L (hL : 0≤L),
      ‖changeOp a α δ L hα hδ.1 hL‖≤M*δ := by
  obtain ⟨C,hC,HK⟩:=kernel_bound_uniform Pmax (1/4) hmax (by norm_num) (by norm_num)
  obtain ⟨M,hM,HM⟩:=weight_change_uniform (Icc 0 Pmax) kernel (fun a _=>(kernel_continuous a).aestronglyMeasurable) (1/4) C (by norm_num) hC.le HK
  refine ⟨M,hM,?_⟩
  intro a ha δ hδ L hL
  have Hd : δ∈Icc (0:ℝ) ((1/4)/2) := ⟨hδ.1,by linarith [hδ.2]⟩
  have Hp := HM a ha δ Hd
  let A:=changeOp a α δ L hα hδ.1 hL
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM.le hδ.1)
  intro x
  have H := dominated_L2 (p a δ) (⇑x) (⇑(A x)) Hp.1 (fun _=>p_nonneg a δ _ hδ.1)
    C hC.le (p_bounded a δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le (HK a ha))
    (Lp.memLp x) (Lp.memLp (A x)) (change_pointwise_nonneg a α δ L ha.1 hα hδ.1 hL Hp.1 C hC.le
      (p_bounded a δ (1/4) C hδ.1 (by norm_num) Hd.2 hC.le (HK a ha)) x)
  rw [← L2_norm_sq,← L2_norm_sq] at H
  have Hi : 0≤∫ u:ℝ,p a δ u := integral_nonneg (fun _=>p_nonneg a δ _ hδ.1)
  have Hsq := pow_le_pow_left₀ Hi Hp.2 2
  have H' := H.trans (mul_le_mul_of_nonneg_right Hsq (sq_nonneg ‖x‖))
  nlinarith [norm_nonneg (A x),mul_nonneg (mul_nonneg hM.le hδ.1) (norm_nonneg x)]


theorem exp_inverse_bound_uniform (Pmax α η : ℝ) (hmax:0≤Pmax)  (hα : 1/2≤α) (hη : 0<η) :
    ∃ δ>0,δ<η ∧ δ≤1/8 ∧ ∃ B>0,∀ a∈Icc 0 Pmax,∀ (u:H)
      (hu : MemLp (fun t=>Real.exp (δ*max 0 t)*u t) 2 volume),
      eLpNorm (fun t=>Real.exp (δ*max 0 t)*(Ring.inverse (Khalf a α hα) u) t) 2 volume ≤
      ENNReal.ofReal (B*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) := by
  obtain ⟨c,hc,hc1,HC⟩:=coercivity_frequency_uniform Pmax α hmax hα
  obtain ⟨M,hM,HM⟩:=change_norm_uniform Pmax α hmax hα
  let δ:=min (η/2) (min (1/8) (c/(2*M)))
  have hd : 0<δ := by dsimp [δ];positivity
  have hη' : δ<η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : δ≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ≤c/(2*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hη',hd1,2*c⁻¹,by positivity,?_⟩
  intro a ha u hu
  have Hhalf:=(HC a ha).2
  let K:=Khalf a α hα
  let V:=Ring.inverse K
  let z:=V u
  have hK : IsUnit K := coercive_unit K c hc Hhalf
  have hV : ‖V‖≤c⁻¹ := inverse_bound K c hc Hhalf
  have hz : K z=u := by
    have H := congrArg (fun T:H→L[ℝ] H=>T u) (Ring.mul_inverse_cancel K hK)
    exact H
  apply unclip_norm δ hd.le z (2*c⁻¹*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) (by positivity)
  intro L hL
  have Hsmall : ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤1/(2*c⁻¹) := by
    have H := HM a ha δ ⟨hd.le,hd1⟩ L hL
    change ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤M*δ at H
    refine H.trans ?_
    have h := (mul_le_mul_of_nonneg_left hd2 hM.le)
    have E : M*(c/(2*M))=1/(2*c⁻¹) := by field_simp [hM.ne',hc.ne']
    exact h.trans_eq E
  have H := clipped_solution K V (W δ L hd.le hL) (J δ L hd.le hL) c⁻¹ (by positivity)
    (Ring.inverse_mul_cancel K hK) (JW δ L hd.le hL) hV Hsmall z u hz
  exact H.trans (mul_le_mul_of_nonneg_left (W_norm_le δ L hd.le hL u hu) (by positivity))



#print axioms kernel_even_nonneg
#print axioms kernel_abs_plus_nonneg
#print axioms kernel_bound_uniform
#print axioms weight_change_uniform
#print axioms change_pointwise_nonneg
#print axioms change_norm_uniform
#print axioms exp_inverse_bound_uniform
end Hilbert18UniformExpInverse
