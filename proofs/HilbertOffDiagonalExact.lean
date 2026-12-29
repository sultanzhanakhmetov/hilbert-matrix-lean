import HilbertOffDiagonalMoment
import LogEmbeddingLimitConjugation
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set MeasureTheory Metric
open scoped Topology InnerProductSpace ENNReal
namespace HilbertOffDiagonalExact
open LogEmbeddingHilbert LogEmbeddingHalfline LogEmbeddingCorrectionTrace LogEmbeddingFunctional
open LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingStrong LogEmbeddingVIdentify
open LogEmbeddingLimitConjugation LogEmbeddingExpCorrection HilbertOffDiagonalMoment HilbertStatement ReferenceSymbolAnalytic ReferenceSymbolSmooth
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNuclear
set_option maxHeartbeats 1800000

theorem basis_countable {κ : Type} (b : HilbertBasis κ ℝ H) : Countable κ := by
  classical
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := inferInstance
  have Hd : Pairwise (fun i j : κ => Disjoint (ball (b i) (1/2:ℝ)) (ball (b j) (1/2:ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have H1 : dist (b i) (b j) < 1 := by
      have H := dist_triangle_right (b i) (b j) x
      rw [dist_comm (b i) x,dist_comm (b j) x] at H
      have h1 : dist x (b i)<1/2 := hx
      have h2 : dist x (b j)<1/2 := hy
      linarith
    have E : (dist (b i) (b j))^2=2 := by
      rw [dist_eq_norm,norm_sub_sq_real,(b.orthonormal).1 i,(b.orthonormal).1 j,(b.orthonormal).2 hij]
      norm_num
    nlinarith [dist_nonneg (x:=b i) (y:=b j)]
  exact Hd.countable_of_isOpen_disjoint (fun _ => isOpen_ball) (fun _ => ⟨_,mem_ball_self (by norm_num)⟩)

noncomputable def rk (a t : ℝ) (u : ℝ) : ℝ :=
  (Ici (0:ℝ)).indicator (fun u => v a (t-u)) u

theorem rk_memLp (a t : ℝ) : MemLp (rk a t) 2 volume :=
  (v_row_memLp a t).indicator measurableSet_Ici

noncomputable def rkLp (a t : ℝ) : H := (rk_memLp a t).toLp (rk a t)

theorem rk_inner (a t : ℝ) (f : H) : ⟪rkLp a t,f⟫_ℝ=∫ u, rk a t u*f u := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(rk_memLp a t).coeFn_toLp] with u hu
  change ⟪rkLp a t u,f u⟫_ℝ=_
  rw [show rkLp a t u=rk a t u from hu]
  simp [mul_comm]

theorem offLim_ae (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (f : H) :
    ⇑(offLim α hα (U a) f)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp a t,f⟫_ℝ) := by
  let q := posProj f
  have H1 := negProj_ae (slim α hα (U a) q)
  have H2 := slim_v_ae a α ha hα q
  filter_upwards [H1,H2] with t ht h2
  change negProj (slim α hα (U a) q) t=_
  rw [ht]
  by_cases h : t∈Iio (0:ℝ)
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,h2,convV_inner,rk_inner]
    rw [real_inner_comm]
    change ⟪row a t,q⟫_ℝ=_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(v_row_memLp a t).coeFn_toLp,posProj_ae f] with u hu hv
    change ⟪row a t u,q u⟫_ℝ=_
    rw [show row a t u=v a (t-u) from hu,show q u=(Ici 0).indicator f u from hv]
    unfold rk
    by_cases hs : u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem hs,mul_comm]
    · simp [Set.indicator_of_notMem hs]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem rk_norm_sq (a t : ℝ) : ‖rkLp a t‖^2=∫ u in Ici (0:ℝ), v a (t-u)^2 := by
  rw [L2_norm_sq]
  have E : (∫ u, (rkLp a t u)^2)=∫ u, (rk a t u)^2 := by
    apply integral_congr_ae
    filter_upwards [(rk_memLp a t).coeFn_toLp] with u hu
    rw [show rkLp a t u=rk a t u from hu]
  rw [E,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with u
  unfold rk
  by_cases h : u∈Ici (0:ℝ)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem offLim_hs_exact (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) {κ : Type} (b : HilbertBasis κ ℝ H) :
    (∑' i,‖offLim α hα (U a) (b i)‖^2)=2*Qv a := by
  letI := basis_countable b
  let A := offLim α hα (U a)
  have hA : IsHS b A := (LogEmbeddingSmoothHS.offdiag_smooth_HSConv α hα (U a) (U_smooth a ha) b).limit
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
      (Iio (0:ℝ)).indicator (fun t => ⟪rkLp a t,b i⟫_ℝ) t := by
    rw [ae_all_iff]
    exact fun i => offLim_ae a α ha hα (b i)
  have HE : (fun t : ℝ => ∑' i : κ,(A (b i) t)^2)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ‖rkLp a t‖^2) := by
    filter_upwards [HA] with t ht
    by_cases h : t∈Iio (0:ℝ)
    · rw [Set.indicator_of_mem h]
      calc
        _ = ∑' i, ‖⟪b i,rkLp a t⟫_ℝ‖^2 := by
          apply tsum_congr
          intro i
          rw [ht i,Set.indicator_of_mem h,real_inner_comm,Real.norm_eq_abs,sq_abs]
        _ = _ := (parseval_sq b (rkLp a t)).tsum_eq
    · rw [Set.indicator_of_notMem h]
      simp [ht,Set.indicator_of_notMem h]
  simp_rw [rk_norm_sq] at HE
  rw [← rowMoment a,← integral_indicator measurableSet_Iio,← integral_congr_ae HE,← H3]
  simp_rw [← L2_norm_sq]
  rfl

theorem cross_trace_Qv (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (s : ℝ)
    {κ : Type} (b : HilbertBasis κ ℝ H) :
    crossTrace b (offLim α hα (U a)) (offLimInv α hα (expSym s (U a)))=2*s*Qv a := by
  rw [cross_trace_linear a α ha hα s b]
  unfold crossTrace
  simp only [ContinuousLinearMap.adjoint_adjoint,real_inner_self_eq_norm_sq]
  rw [offLim_hs_exact a α ha hα b]
  ring

#print axioms basis_countable
#print axioms offLim_hs_exact
#print axioms cross_trace_Qv
end HilbertOffDiagonalExact
