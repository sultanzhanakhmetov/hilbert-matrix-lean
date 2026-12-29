import Hilbert18NearJets
import HilbertSmoothNormBound5
import HilbertWeightedCutoff5
open Set Finset
namespace Hilbert18UniformCoeff
open Hilbert18JetAlgebra Hilbert18JetTransfer Hilbert18NearJets GreenSmoothFunctional
open HilbertSmoothNormBound5 HilbertWeightedCutoff5 HilbertReciprocalCoercivity
open HilbertWFlat ReferenceSymbolAnalytic

theorem UB_coeff5 {P : Set ℝ} {F : ℝ→ℝ→ℝ} (H : UB P (Icc 0 4) F) :
    ∃ C≥0,∀ p∈P,(∑' j, |a (F p) j| *((j:ℝ)+1)^4)≤C := by
  choose M hM HM using H.2
  let B:=∑ j∈range 6,M j
  have hB:0≤B := sum_nonneg (fun j hj=>hM j)
  refine ⟨7680*B*Real.sqrt FourierC3Bound.reciprocalSquareSum,by positivity,?_⟩
  intro p hp
  apply coeff_norm_bound5 (F p) (fun u hu=>H.1 p hp u hu 5) B hB
  intro u hu j hj
  have HH:=HM j p hp u hu
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at HH
  exact HH.trans (single_le_sum (f:=M) (fun i hi=>hM i) (mem_range.mpr (by omega)))

theorem circle_eq_of_eqOn {F G : ℝ→ℝ} (H : EqOn F G (Icc 0 4)) :
    circleFunction F=circleFunction G := by
  funext t
  unfold circleFunction
  rw [H (angleArg_mem t)]

theorem coeff_eq_of_eqOn {F G : ℝ→ℝ} (H : EqOn F G (Icc 0 4)) : a F=a G := by
  unfold a
  rw [circle_eq_of_eqOn H]

theorem m_smooth5_nonnegative (A p : ℝ) (hA:0≤A) (hp:p∈Icc 0 A) :
    ContDiffOn ℝ 5 (m p) (Icc 0 4) := by
  have H : ContDiffOn ℝ 5 (mExt p) (Icc 0 4) := fun u hu=>((mExt_UB A hA).1 p hp u hu 5).contDiffWithinAt
  exact H.congr (fun u hu=>(mExt_eq p u hu.1).symm)

theorem m_coeff_uniform (A : ℝ) (hA : 0≤A) :
    ∃ C≥0,∀ p∈Icc 0 A,(∑' j, |a (m p) j| *((j:ℝ)+1)^4)≤C := by
  obtain ⟨C,hC,HC⟩:=UB_coeff5 (mExt_UB A hA)
  refine ⟨C,hC,?_⟩
  intro p hp
  rw [← coeff_eq_of_eqOn (F:=mExt p) (G:=m p) (fun u hu=>mExt_eq p u hu.1)]
  exact HC p hp

theorem U_coeff_uniform (A : ℝ) (hA : 0≤A) :
    ∃ C≥0,∀ p∈Icc 0 A,(∑' j, |a (U p) j| *((j:ℝ)+1)^4)≤C := by
  obtain ⟨C,hC,HC⟩:=UB_coeff5 (UExt_UB A hA)
  refine ⟨C,hC,?_⟩
  intro p hp
  rw [← coeff_eq_of_eqOn (F:=UExt p) (G:=U p) (fun u hu=>UExt_eq p u hu.1)]
  exact HC p hp

theorem W_coeff_uniform (A : ℝ) (hA : 0≤A) :
    ∃ C≥0,∀ p∈Icc 0 A,(∑' j, |a (Wspec p) j| *((j:ℝ)+1)^4)≤C :=
  UB_coeff5 (W_UB A hA)

#print axioms UB_coeff5
#print axioms circle_eq_of_eqOn
#print axioms coeff_eq_of_eqOn
#print axioms m_smooth5_nonnegative
#print axioms m_coeff_uniform
#print axioms U_coeff_uniform
#print axioms W_coeff_uniform
end Hilbert18UniformCoeff
