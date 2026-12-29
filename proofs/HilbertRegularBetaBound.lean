import HilbertIncompleteBetaAsymptotic
import Mathlib.Analysis.Calculus.DSlope

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRegularBetaBound
open HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def G (u : ℂ) (x : ℝ) : ℂ := (1-(x:ℂ))^u
noncomputable def R (u d : ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)^d*dslope (G u) 0 x

theorem G_continuousOn (u : ℂ) (hu : 0<u.re) : ContinuousOn (G u) (Icc 0 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact (continuousAt_cpow_const_of_re_pos (Or.inl (by
    rw [sub_re,one_re,ofReal_re]; linarith [hx.2])) hu).comp (continuous_const.sub continuous_ofReal).continuousAt

theorem G_differentiableAt_zero (u : ℂ) : DifferentiableAt ℝ (G u) 0 := by
  have H := ((hasDerivAt_id (0:ℂ)).const_sub 1).cpow_const (c:=u)
    (by simp [id_eq,one_mem_slitPlane])
  exact H.comp_ofReal.differentiableAt

theorem regSlope_cont (u : ℂ) (hu : 0<u.re) :
    ContinuousOn (dslope (G u) 0) (Icc 0 1) := by
  intro x hx
  by_cases h : x=0
  · subst x
    exact (continuousAt_dslope_same.mpr (G_differentiableAt_zero u)).continuousWithinAt
  · exact (continuousWithinAt_dslope_of_ne h).mpr (G_continuousOn u hu x hx)

theorem regSlope_eq (u : ℂ) (x : ℝ) (hx : 0<x) :
    dslope (G u) 0 x=((1-(x:ℂ))^u-1)/(x:ℂ) := by
  rw [dslope_of_ne _ hx.ne',slope_def_module]
  simp [G,Complex.real_smul,div_eq_mul_inv,mul_comm]

theorem R_eq (u d : ℂ) (x : ℝ) (hx : 0<x) :
    R u d x=(x:ℂ)^(d-1)*((1-(x:ℂ))^u-1) := by
  have hx' : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.ne'
  unfold R
  rw [regSlope_eq u x hx, div_eq_mul_inv,← mul_assoc,mul_right_comm,
    ← cpow_neg_one,← cpow_add _ _ hx']
  congr 2

theorem R_integrable (u d : ℂ) (hu : 0<u.re) (hd : d.re=0) :
    IntegrableOn (R u d) (Ioo 0 1) := by
  have hI : IntegrableOn (dslope (G u) 0) (Icc 0 1) volume :=
    (regSlope_cont u hu).integrableOn_compact isCompact_Icc
  have hI' := hI.mono_set Ioo_subset_Icc_self
  apply Integrable.mono' hI'.norm
  · have H : Measurable (fun x : ℝ => (x:ℂ)^d) := by fun_prop
    exact H.aestronglyMeasurable.mul hI'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [R,norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,hd,Real.rpow_zero,one_mul]

theorem R_boundary (u d : ℂ) (hu : 0<u.re) (hd : d.re=0) :
    ContinuousOn (fun x : ℝ => (x:ℂ)^d*(G u x-1)) (Icc 0 1) := by
  intro x hx
  by_cases h : x=0
  · subst x
    have HG := (G_continuousOn u hu 0 (by simp)).sub (continuousWithinAt_const (b:=(1:ℂ)))
    change Tendsto (fun x : ℝ => G u x-1) (𝓝[Icc 0 1] 0) (𝓝 (G u 0-1)) at HG
    rw [show G u 0-1=0 by simp [G]] at HG
    have HG' := HG
    have H := HG'.norm
    simp only [norm_zero] at H
    have H0 : (fun x : ℝ => (x:ℂ)^d*(G u x-1)) 0=0 := by simp [G]
    change Tendsto (fun x : ℝ => (x:ℂ)^d*(G u x-1)) (𝓝[Icc 0 1] 0) (𝓝 ((0:ℂ)^d*(G u 0-1)))
    rw [show G u 0-1=0 by simp [G],mul_zero]
    apply squeeze_zero_norm' _ H
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx.1.eq_or_lt with hx0|hx0
    · subst x; simp [G]
    · rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx0,hd,Real.rpow_zero,one_mul]
  · exact ((continuous_ofReal.continuousAt.cpow continuousAt_const
      (ofReal_mem_slitPlane.mpr (lt_of_le_of_ne hx.1 (Ne.symm h)))).continuousWithinAt).mul
        ((G_continuousOn u hu x hx).sub continuousWithinAt_const)

#print axioms G_continuousOn
#print axioms regSlope_cont
#print axioms R_eq
#print axioms R_integrable
#print axioms R_boundary
end HilbertRegularBetaBound
