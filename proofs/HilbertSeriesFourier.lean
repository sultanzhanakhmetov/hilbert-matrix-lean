import HilbertRealFourierConv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Set MeasureTheory Complex Finset
open scoped Topology ENNReal
namespace HilbertSeriesFourier
open HilbertRealFourierConv ScalarFourierConvolution LogEmbeddingHilbert
set_option maxHeartbeats 2000000

theorem fourier_series (x:ℕ→H) (y:H)
    (HX:HasSum x y) (HI:∀ n,Integrable (⇑(x n))) (HS:Summable (fun n=>∫ t,‖x n t‖)) :
    Integrable (⇑y) ∧ ∀ a:ℝ,transform (⇑y) a=∑' n:ℕ,transform (⇑(x n)) a := by
  have hl : (∑' n:ℕ,∫⁻ t,‖x n t‖ₑ)≠∞ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (HI _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>integral_nonneg (fun t=>norm_nonneg _)) HS]
    exact ENNReal.ofReal_ne_top
  have Hlt : ∫⁻ t,∑' n:ℕ,‖x n t‖ₑ <∞ := by
    rw [lintegral_tsum (fun n=>(Lp.aestronglyMeasurable (x n)).enorm)]
    exact hl.lt_top
  have Hae : ∀ᵐ t ∂volume,Summable (fun n=>‖x n t‖) := by
    have H := ae_lt_top' (AEMeasurable.ennreal_tsum (fun n=>(Lp.aestronglyMeasurable (x n)).enorm)) Hlt.ne
    filter_upwards [H] with t ht
    change Summable (fun n:ℕ=>(‖x n t‖₊:ℝ))
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact ht.ne
  let P:=fun n:ℕ=>∑ j∈range n,x j
  have HP : Tendsto P atTop (𝓝 y):=HX.tendsto_sum_nat
  obtain ⟨ns,hns,Hsub⟩:=(tendstoInMeasure_of_tendsto_Lp HP).exists_seq_tendsto_ae
  have Hcoe (n:ℕ):⇑(P n)=ᵐ[volume](fun t=>∑ j∈range n,x j t) := by
    induction n with
    | zero=>simpa [P] using Lp.coeFn_zero ℝ 2 volume
    | succ n ih=>
      dsimp [P] at ih ⊢
      rw [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ j∈range n,x j) (x n),ih] with t h1 h2
      rw [h1,Pi.add_apply,h2,sum_range_succ]
  have HE : ⇑y=ᵐ[volume](fun t=>∑' n:ℕ,x n t) := by
    filter_upwards [Hsub,Hae,eventually_countable_forall.mpr Hcoe] with t ht hs hc
    have Ht : Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j t) atTop (𝓝 (∑' n:ℕ,x n t)) :=
      (Summable.of_norm hs).hasSum.tendsto_sum_nat.comp hns.tendsto_atTop
    have Hy : Tendsto (fun k:ℕ=>∑ j∈range (ns k),x j t) atTop (𝓝 (y t)) := ht.congr (fun k=>hc (ns k))
    exact tendsto_nhds_unique Hy Ht
  have Hyi : Integrable (⇑y) := by
    refine ⟨Lp.aestronglyMeasurable y,?_⟩
    change (∫⁻ t,‖y t‖ₑ)<∞
    refine (lintegral_mono_ae ?_).trans_lt Hlt
    filter_upwards [HE,Hae] with t ht hs
    rw [ht]
    exact enorm_tsum_le_tsum_enorm
  refine ⟨Hyi,?_⟩
  intro a
  unfold transform FT twist
  have E : (fun t:ℝ=>phase (-a) t*(y t:ℂ))=ᵐ[volume](fun t=>∑' n:ℕ,phase (-a) t*(x n t:ℂ)) := by
    filter_upwards [HE,Hae] with t ht hs
    rw [ht,Complex.ofReal_tsum,tsum_mul_left]
  rw [integral_congr_ae E]
  apply integral_tsum
  · intro n
    exact (twist_integrable (-a) _ (Complex.ofRealCLM.integrable_comp (HI n))).aestronglyMeasurable
  · have E (n:ℕ) (t:ℝ):‖phase (-a) t*(x n t:ℂ)‖ₑ=‖x n t‖ₑ := by
      simp only [← ofReal_norm_eq_enorm, norm_mul,phase_norm,one_mul,Complex.norm_real]
    simp_rw [E]
    exact hl

#print axioms fourier_series
end HilbertSeriesFourier
