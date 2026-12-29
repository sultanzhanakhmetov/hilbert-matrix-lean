import Hilbert18UniformPositiveRate
import Hilbert18UniformSymbol
import Hilbert18PositiveGram
open Filter Set MeasureTheory Matrix
open scoped Topology ENNReal
namespace Hilbert18ConstantContinuous
open HilbertPivotLogBounds Hilbert18UniformPositiveRate Hilbert18UniformSymbol PositiveDeterminantAsymptotic PositiveHilbertFactor DualHahnCore DualHahnOrthogonality HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

theorem gram_continuous (α A:ℝ) (hα:1/2≤α) (hA:0≤A) (n:ℕ) :
    ContinuousOn (fun a=>positiveGram a α n) (Icc 0 A) := by
  obtain ⟨l,u,hl,H⟩:=hY_uniform_bounds A hA
  have Hy (y:ℝ):Continuous (fun a=>hY a y):=hX_joint_continuous.comp (continuous_id.prodMk continuous_const)
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous ((Icc (0:ℝ) A).restrict (fun a=>(positiveGram a α n) i j))
  apply continuousOn_iff_continuous_restrict.mp
  change ContinuousOn (fun a=>∫ y,q α y i.val*q α y j.val*hY a y ∂spectralY α) (Icc 0 A)
  apply continuousOn_of_dominated (bound:=fun y=>u*|q α y i.val*q α y j.val|)
  · intro a ha
    exact (((q_continuous α _).mul (q_continuous α _)).mul (hY_continuous a)).aestronglyMeasurable
  · intro a ha
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hl.le.trans (H a ha y).1)]
    exact (mul_le_mul_of_nonneg_left (H a ha y).2 (abs_nonneg _)).trans_eq (by ring)
  · exact (spectral_q_product_integrable α hα i j).abs.const_mul u
  · filter_upwards with y
    exact (continuous_const.mul (Hy y)).continuousOn

theorem log_constant_continuous (α A:ℝ) (hα:1/2≤α) (hA:0≤A) :
    ContinuousOn (fun a=>logConstant a α) (Icc 0 A) := by
  obtain ⟨C,hC,HC⟩:=positive_log_rate_uniform A α hA hα
  let f:=fun n:ℕ=>fun a:ℝ=>Real.log (positiveGram a α n).det-v0 a*Real.log (anchor α n)
  have Hfc (n:ℕ):ContinuousOn (f n) (Icc 0 A) := by
    have H:=gram_continuous α A hα hA n
    rw [continuousOn_iff_continuous_restrict] at H
    have HD:ContinuousOn (fun a=>(positiveGram a α n).det) (Icc 0 A):=
      continuousOn_iff_continuous_restrict.mpr H.matrix_det
    exact (HD.log (fun a ha=>(positive_det_pos_nonneg a α ha.1 hα n).ne')).sub
      ((by unfold v0 exponent;fun_prop : Continuous (fun a=>v0 a*Real.log (anchor α n))).continuousOn)
  have HT:TendstoUniformlyOn f (fun a=>logConstant a α) atTop (Icc 0 A):=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have Hn := (anchor_tendsto α).eventually_ge_atTop (max 1 (C/ε+1))
    filter_upwards [HC,Hn] with n Hn Hbig a ha
    have hp:0<anchor α n:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans Hbig)
    have Hsmall:C/(anchor α n)^2<ε:=by
      apply (div_lt_iff₀ (sq_pos_of_pos hp)).mpr
      have H1:C/ε+1≤anchor α n:=(le_max_right _ _).trans Hbig
      have H2:1≤anchor α n:=(le_max_left _ _).trans Hbig
      have H3:=mul_le_mul_of_nonneg_right H1 hε.le
      rw [add_mul,div_mul_cancel₀ _ hε.ne'] at H3
      nlinarith [mul_le_mul_of_nonneg_right H2 (mul_nonneg hp.le hε.le)]
    rw [Real.dist_eq,abs_sub_comm]
    exact (Hn a ha).trans_lt Hsmall
  exact HT.continuousOn (Eventually.of_forall Hfc)

theorem exp_constant_bounds (α A:ℝ) (hα:1/2≤α) (hA:0≤A) :
    ∃ l u:ℝ,0<l ∧ 0<u ∧ ∀ a∈Icc 0 A,l≤Real.exp (logConstant a α) ∧ Real.exp (logConstant a α)≤u := by
  have HC:=log_constant_continuous α A hα hA
  obtain ⟨u,Hu⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) A)).bddAbove_image HC
  obtain ⟨l,Hl⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) A)).bddBelow_image HC
  exact ⟨Real.exp l,Real.exp u,Real.exp_pos _,Real.exp_pos _,fun a ha=>⟨Real.exp_le_exp.mpr (Hl (mem_image_of_mem _ ha)),Real.exp_le_exp.mpr (Hu (mem_image_of_mem _ ha))⟩⟩
#print axioms gram_continuous
#print axioms log_constant_continuous
#print axioms exp_constant_bounds
end Hilbert18ConstantContinuous
