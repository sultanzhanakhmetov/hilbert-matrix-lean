import LogEmbeddingDominated
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory
open scoped Topology
namespace LogEmbeddingOffDiagonal
open LogEmbeddingScalar LogEmbeddingIndices LogEmbeddingDominated
set_option maxHeartbeats 1000000

noncomputable def μ : Measure (ℝ×ℝ) :=
  (volume.restrict (Iio (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))

noncomputable def err (α : ℝ) (n : ℕ) (p : ℝ×ℝ) : ℝ :=
  (embedded α n p.1 p.2-Real.exp (-|p.1-p.2|/2))^2

theorem idx_measurable (n : ℕ) : Measurable (idx n) := by
  unfold idx posIndex
  exact (measurable_of_countable (f:=fun k : ℕ => k-1)).comp (Nat.measurable_floor.comp (by fun_prop))

theorem embedded_measurable (α : ℝ) (n : ℕ) : Measurable (fun p : ℝ×ℝ => embedded α n p.1 p.2) := by
  have Hidx1 : Measurable (fun p : ℝ×ℝ => idx n p.1) := (idx_measurable n).comp measurable_fst
  have Hidx2 : Measurable (fun p : ℝ×ℝ => idx n p.2) := (idx_measurable n).comp measurable_snd
  have Hpos : Measurable (posIndex n) := by unfold posIndex; exact Nat.measurable_floor.comp (by fun_prop)
  unfold embedded kernel
  apply Measurable.ite
  · exact ((measurableSet_le measurable_const (Hpos.comp measurable_fst)).inter (measurableSet_le measurable_const (Hpos.comp measurable_snd)))
  · exact ((measurable_of_countable (f:=G α)).comp (Hidx1.max Hidx2)).div
      (Real.continuous_sqrt.measurable.comp (((measurable_of_countable (f:=len)).comp Hidx1).mul
        ((measurable_of_countable (f:=len)).comp Hidx2)))
  · exact measurable_const

theorem bound_integrable : Integrable (fun p : ℝ×ℝ => 289*Real.exp (p.1-p.2)) μ := by
  have H1 := (integrableOn_exp_Iic (0:ℝ)).mono_set Iio_subset_Iic_self
  have H2 := integrableOn_exp_neg_Ioi (0:ℝ)
  have H := (H1.mul_prod H2).const_mul (289:ℝ)
  convert H using 1
  funext p
  rw [Real.exp_sub,Real.exp_neg,div_eq_mul_inv]

theorem ae_sign : ∀ᵐ p ∂μ, p.1<0 ∧ 0<p.2 := by
  unfold μ
  rw [Measure.ae_prod_iff_ae_ae (by exact (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_const measurable_snd))]
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with t ht
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
  exact ⟨ht,hu⟩

theorem err_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    ∀ᵐ p ∂μ, ‖err α n p‖≤289*Real.exp (p.1-p.2) := by
  filter_upwards [ae_sign] with p hp
  unfold err
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have HB := embedded_bound α ha n p.1 p.2
  have H := (abs_sub (embedded α n p.1 p.2) (Real.exp (-|p.1-p.2|/2))).trans (add_le_add HB (le_of_eq (abs_of_pos (Real.exp_pos _))))
  have HP := pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [sq_abs] at HP
  refine HP.trans_eq ?_
  rw [show 16*Real.exp (-|p.1-p.2|/2)+Real.exp (-|p.1-p.2|/2)=17*Real.exp (-|p.1-p.2|/2) by ring,
    mul_pow,← Real.exp_nat_mul,abs_of_nonpos (by linarith [hp.1,hp.2] : p.1-p.2≤0)]
  congr 1
  norm_num
  ring

theorem offdiagonal_L2 (α : ℝ) (ha : 1/2≤α) :
    Tendsto (fun n => ∫ p, err α n p ∂μ) atTop (𝓝 0) := by
  have HM (n : ℕ) : AEStronglyMeasurable (err α n) μ := by
    unfold err
    exact (((embedded_measurable α n).sub (by fun_prop)).pow_const _).aestronglyMeasurable
  have H := tendsto_integral_filter_of_dominated_convergence (l:=atTop) (μ:=μ)
    (F:=err α) (f:=fun _ => (0:ℝ)) (fun p => 289*Real.exp (p.1-p.2))
    (Eventually.of_forall HM) (Eventually.of_forall (err_bound α ha)) bound_integrable ?_
  · simpa using H
  · filter_upwards with p
    have H := (embedded_tendsto α ha p.1 p.2).sub_const (Real.exp (-|p.1-p.2|/2))
    simpa [err] using H.pow 2

#print axioms embedded_measurable
#print axioms offdiagonal_L2
end LogEmbeddingOffDiagonal
