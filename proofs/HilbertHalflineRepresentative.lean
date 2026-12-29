import HilbertHalflinePoint
import HilbertHalflineInput
import HilbertConvContinuity
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertHalflineRepresentative
open HilbertReciprocalCoercivity HilbertHalflinePoint HilbertHalflineInput HilbertKernelRegularity
  HilbertReciprocalConvolution HilbertExpInputL1 HilbertConvContinuity CoerciveCompression
  LogEmbeddingHilbert
set_option maxHeartbeats 1500000

noncomputable def sol (a : ℝ) (u : ℝ→ℝ) (z : H) (t : ℝ) :=
  u (max 0 t)-HilbertSmoothConvolutionDerivative.conv (kernel a) (HilbertHalflineInput.ext (⇑z)) t

theorem conv_ext (a : ℝ) (z : ℝ→ℝ) (t : ℝ) :
    HilbertSmoothConvolutionDerivative.conv (kernel a) (HilbertHalflineInput.ext z) t=
       ∫ v in Ici (0:ℝ),kernel a (t-v)*z v := by
  unfold HilbertSmoothConvolutionDerivative.conv HilbertHalflineInput.ext
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv:v∈Ici (0:ℝ)
  · simp [Set.indicator_of_mem hv]
  · simp [Set.indicator_of_notMem hv]

theorem sol_rep (a α : ℝ) (ha : 0<a) (hα : 1/2≤α)
    (u : ℝ→ℝ) (hu : ContinuousOn u (Ici 0)) (uH : H)
    (HU : ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u) (z : H)
    (Hz : Khalf a α hα z=uH)
    (δ : ℝ) (hδ : 0<δ)
    (HW : MemLp (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume) :
    Continuous (sol a u z) ∧
      (HilbertHalflineInput.ext (sol a u z))=ᵐ[volume]⇑z ∧
      (∀ t≥0, sol a u z t+(∫ v in Ici (0:ℝ),kernel a (t-v)*sol a u z v)=u t) ∧
      MemLp (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext (sol a u z) t) 2 volume := by
  obtain ⟨HZ,HZi⟩:=weighted_halfline_input (⇑z) δ hδ HW
  obtain ⟨C,hC,HK⟩:=kernel_bdd a ha
  have Hcont : Continuous (sol a u z) :=
    (continuous_ext u hu).sub (conv_continuous (kernel a) (HilbertHalflineInput.ext (⇑z)) (kernel_continuous a) HZi C hC.le
      (fun t=>by simpa only [Real.norm_eq_abs] using HK t))
  have HA := Khalf_ae a α ha hα z
  rw [Hz] at HA
  have HE : HilbertHalflineInput.ext (sol a u z)=ᵐ[volume]⇑z := by
    filter_upwards [HA,HU] with t hK huH
    unfold HilbertHalflineInput.ext at huH ⊢
    by_cases ht:0≤t
    · have hm:t∈Ici (0:ℝ):=ht
      simp only [Set.indicator_of_mem hm] at huH hK ⊢
      unfold sol
      rw [max_eq_right ht,conv_ext]
      linarith
    · have hm:t∉Ici (0:ℝ):=ht
      simp only [Set.indicator_of_notMem hm,add_zero] at huH hK ⊢
      exact huH.symm.trans hK
  refine ⟨Hcont,HE,?_,?_⟩
  · intro t ht
    have H : (∫ v in Ici (0:ℝ),kernel a (t-v)*sol a u z v)=∫ v in Ici (0:ℝ),kernel a (t-v)*z v := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae HE,ae_restrict_mem measurableSet_Ici] with v hv hm
      simp only [HilbertHalflineInput.ext,Set.indicator_of_mem hm] at hv
      rw [hv]
    rw [H]
    unfold sol
    rw [max_eq_right ht,conv_ext]
    ring
  · exact (memLp_congr_ae (by filter_upwards [HE] with v hv;rw [hv] : (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext (sol a u z) t)=ᵐ[volume](fun t=>Real.exp (δ*max 0 t)*z t))).mpr HW

#print axioms sol_rep
end HilbertHalflineRepresentative
