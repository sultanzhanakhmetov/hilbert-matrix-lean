import Hilbert18MinusOffDiagonalMoment
import Hilbert18MinusConvolution
import HilbertOffDiagonalExact
open Filter Set MeasureTheory Metric
open scoped Topology InnerProductSpace ENNReal
namespace Hilbert18MinusOffDiagonalExact
open LogEmbeddingHilbert LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingFunctional LogEmbeddingStrong LogEmbeddingVIdentify
open LogEmbeddingLimitConjugation LogEmbeddingExpCorrection Hilbert18MinusOffDiagonalMoment Hilbert18MinusKernel HilbertBelowSymbol HilbertBelowSymbolDerivative Hilbert18MinusConvolution Hilbert18MinusLp HilbertOffDiagonalExact
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNuclear
open Hilbert18MinusKernel
set_option maxHeartbeats 1800000
noncomputable def rk (a t : ℝ) (u : ℝ) : ℝ :=
  (Ici (0:ℝ)).indicator (fun u => w a (t-u)) u

theorem rk_memLp (a t : ℝ) (ha:0≤a) (ha1:True) : MemLp (rk a t) 2 volume :=
  (w_row_memLp a t ha ha1).indicator measurableSet_Ici

noncomputable def rkLp (a t : ℝ) (ha:0≤a) (ha1:True) : H := (rk_memLp a t ha ha1).toLp (rk a t)

theorem rk_inner (a t : ℝ) (ha:0≤a) (ha1:True) (f : H) : ⟪rkLp a t ha ha1,f⟫_ℝ=∫ u, rk a t u*f u := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(rk_memLp a t ha ha1).coeFn_toLp] with u hu
  change ⟪rkLp a t ha ha1 u,f u⟫_ℝ=_
  rw [show rkLp a t ha ha1 u=rk a t u from hu]
  simp [mul_comm]

theorem offLim_ae (a α : ℝ) (ha:0≤a) (ha1:True) (hα : 1/2≤α) (f : H) :
    ⇑(offLim α hα (U ((beta a))) f)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp a t ha ha1,f⟫_ℝ) := by
  let q := posProj f
  have H1 := negProj_ae (slim α hα (U ((beta a))) q)
  have H2 := slim_v_ae_below a ha ha1 α hα q
  filter_upwards [H1,H2] with t ht h2
  change negProj (slim α hα (U ((beta a))) q) t=_
  rw [ht]
  by_cases h : t∈Iio (0:ℝ)
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,h2,conv_inner a t ha ha1,rk_inner]
    rw [real_inner_comm]
    change ⟪Hilbert18MinusLp.row a t ha ha1,q⟫_ℝ=_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(w_row_memLp a t ha ha1).coeFn_toLp,posProj_ae f] with u hu hv
    change ⟪Hilbert18MinusLp.row a t ha ha1 u,q u⟫_ℝ=_
    rw [show Hilbert18MinusLp.row a t ha ha1 u=w a (t-u) from hu,show q u=(Ici 0).indicator f u from hv]
    unfold rk
    by_cases hs : u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem hs,mul_comm]
    · simp [Set.indicator_of_notMem hs]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem rk_norm_sq (a t : ℝ) (ha:0≤a) (ha1:True) : ‖rkLp a t ha ha1‖^2=∫ u in Ici (0:ℝ), w a (t-u)^2 := by
  rw [L2_norm_sq]
  have E : (∫ u, (rkLp a t ha ha1 u)^2)=∫ u, (rk a t u)^2 := by
    apply integral_congr_ae
    filter_upwards [(rk_memLp a t ha ha1).coeFn_toLp] with u hu
    rw [show rkLp a t ha ha1 u=rk a t u from hu]
  rw [E,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with u
  unfold rk
  by_cases h : u∈Ici (0:ℝ)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem offLim_hs_exact (a α : ℝ) (ha:0≤a) (ha1:True) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    (∑' i,‖offLim α hα (U ((beta a))) (b i)‖^2)=2*Qw a := by
  letI := basis_countable b
  let A := offLim α hα (U ((beta a)))
  have hA : IsHS b A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U ((beta a))) (U_smooth _ (beta_lt_one a)) b).limit
  have H1 (i : κ) : Integrable (fun t : ℝ => (A (b i) t)^2) := (Lp.memLp _).integrable_sq
  have H2 : Summable (fun i : κ => ∫ t : ℝ, ‖(A (b i) t)^2‖) := by
    have E (i : κ) : (∫ t : ℝ, ‖(A (b i) t)^2‖)=‖A (b i)‖^2 := by
      rw [L2_norm_sq]
      apply integral_congr_ae
      filter_upwards with t
      exact Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [E]
    exact hA
  have H3 := integral_tsum_of_summable_integral_norm H1 H2
  have HA : ∀ᵐ t : ℝ ∂volume, ∀ i : κ, A (b i) t=
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp a t ha ha1,b i⟫_ℝ) t := by
    rw [ae_all_iff]
    exact fun i => offLim_ae a α ha ha1 hα (b i)
  have HE : (fun t : ℝ => ∑' i : κ,(A (b i) t)^2)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ‖rkLp a t ha ha1‖^2) := by
    filter_upwards [HA] with t ht
    by_cases h : t∈Iio (0:ℝ)
    · rw [Set.indicator_of_mem h]
      calc
        _ = ∑' i, ‖⟪b i,rkLp a t ha ha1⟫_ℝ‖^2 := by
          apply tsum_congr
          intro i
          rw [ht i,Set.indicator_of_mem h,real_inner_comm,Real.norm_eq_abs,sq_abs]
        _ = _ := (parseval_sq b (rkLp a t ha ha1)).tsum_eq
    · rw [Set.indicator_of_notMem h]
      simp [ht,Set.indicator_of_notMem h]
  simp_rw [rk_norm_sq] at HE
  rw [← rowMoment a ha ha1,← integral_indicator measurableSet_Iio,← integral_congr_ae HE,← H3]
  simp_rw [← L2_norm_sq]
  rfl


#print axioms rk_memLp
#print axioms rk_inner
#print axioms offLim_ae
#print axioms rk_norm_sq
#print axioms offLim_hs_exact
end Hilbert18MinusOffDiagonalExact
