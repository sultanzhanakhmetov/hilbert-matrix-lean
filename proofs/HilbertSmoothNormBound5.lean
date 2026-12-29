import HilbertSmoothNormBound
import FourierC5Bound
import Mathlib.Analysis.Calculus.ContDiff.Bounds
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace HilbertSmoothNormBound5
open GreenSmoothFunctional HilbertSmoothNormBound
set_option maxHeartbeats 1500000
theorem circleFunction_contDiff5 (U : ℝ → ℝ) (hU : ContDiffOn ℝ 5 U (Icc 0 4)) :
    ContDiff ℝ 5 (circleFunction U) := by
  have ha : ContDiff ℝ 5 angleArg := by unfold angleArg; fun_prop
  have hc : ContDiffOn ℝ 5 (U∘angleArg) univ :=
    hU.comp ha.contDiffOn (fun θ _ => angleArg_mem θ)
  rw [contDiffOn_univ] at hc
  exact Complex.ofRealCLM.contDiff.comp hc

theorem angle_D4 (t:ℝ) : iteratedDeriv 4 angleArg t=2*Real.cos t := by
  rw [show (4:ℕ)=3+1 by norm_num,iteratedDeriv_succ,show (3:ℕ)=2+1 by norm_num,iteratedDeriv_succ,show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one,angle_deriv3]
  exact ((Real.hasDerivAt_sin t).const_mul (2:ℝ)).deriv
theorem angle_D5 (t:ℝ) : iteratedDeriv 5 angleArg t= -2*Real.sin t := by
  rw [show (5:ℕ)=4+1 by norm_num,iteratedDeriv_succ,show iteratedDeriv 4 angleArg=fun t=>2*Real.cos t from funext angle_D4]
  convert ((Real.hasDerivAt_cos t).const_mul (2:ℝ)).deriv using 1 <;> ring

theorem circle_deriv5_bound (U : ℝ→ℝ) (hU : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 5 U u)
    (M:ℝ) (hM:0≤M) (hb:∀ u∈Icc (0:ℝ) 4,∀ j≤5,|iteratedDeriv j U u|≤M) (θ:ℝ) :
    ‖deriv (deriv (deriv (deriv (deriv (circleFunction U))))) θ‖≤3840*M := by
  have HC:ContDiffOn ℝ 5 U (Icc 0 4):=fun u hu=>(hU u hu).contDiffWithinAt
  have HA:ContDiff ℝ 5 angleArg:=by unfold angleArg;fun_prop
  have HD : UniqueDiffOn ℝ (Icc (0:ℝ) 4):=uniqueDiffOn_Icc (by norm_num)
  have Hb (i:ℕ) (hi:i≤5):‖iteratedFDerivWithin ℝ i U (Icc 0 4) (angleArg θ)‖≤M := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv HD ((hU _ (angleArg_mem θ)).of_le (by exact_mod_cast hi)) (angleArg_mem θ),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact hb _ (angleArg_mem θ) i hi
  have Hd (i:ℕ) (hi : 1 ≤ i) (hi5:i≤5):‖iteratedFDerivWithin ℝ i angleArg univ θ‖≤(2:ℝ)^i := by
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    interval_cases i
    · simpa using angle_D1_bound θ
    · exact (angle_D2_bound θ).trans (by norm_num)
    · exact (angle_D3_bound θ).trans (by norm_num)
    · rw [angle_D4,abs_mul];norm_num; nlinarith [abs_le.2 ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩]
    · rw [angle_D5,abs_mul];norm_num; nlinarith [abs_le.2 ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩]
  have H:=norm_iteratedFDerivWithin_comp_le HC HA.contDiffOn (show (5:ℕ)≤(5:WithTop ℕ∞) by norm_num) HD uniqueDiffOn_univ (fun t _=>angleArg_mem t) (mem_univ θ) Hb Hd
  rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
  have Hcomp := (hU _ (angleArg_mem θ)).comp θ HA.contDiffAt
  have E : iteratedDeriv 5 (circleFunction U) θ=((iteratedDeriv 5 (U∘angleArg) θ:ℝ):ℂ) := by
    change iteratedDeriv 5 (Complex.ofRealCLM ∘ (U∘angleArg)) θ=_
    rw [iteratedDeriv_eq_iteratedFDeriv,(Complex.ofRealCLM).iteratedFDeriv_comp_left Hcomp le_rfl,iteratedDeriv_eq_iteratedFDeriv]
    rfl
  have Hderiv : iteratedDeriv 5 (circleFunction U) θ=deriv (deriv (deriv (deriv (deriv (circleFunction U))))) θ := by
    simp only [show (5:ℕ)=4+1 by norm_num,iteratedDeriv_succ,show (4:ℕ)=3+1 by norm_num,show (3:ℕ)=2+1 by norm_num,show (2:ℕ)=1+1 by norm_num,iteratedDeriv_one,iteratedDeriv_zero]
  rw [← Hderiv,E,Complex.norm_real]
  exact H.trans_eq (by norm_num <;> ring)

theorem coeff_norm_bound5 (U : ℝ→ℝ) (hU : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 5 U u)
    (M : ℝ) (hM : 0≤M) (hb : ∀ u∈Icc (0:ℝ) 4, ∀ j≤5, |iteratedDeriv j U u|≤M) :
    (∑' n, |a U n| *((n:ℝ)+1)^4)≤7680*M*Real.sqrt FourierC3Bound.reciprocalSquareSum := by
  have H : ContDiffOn ℝ 5 U (Icc 0 4) := fun u hu=>(hU u hu).contDiffWithinAt
  have HH := FourierC5Bound.cosineCoeff_bound5 (circleFunction U) (circleFunction_contDiff5 U H)
    (circleFunction_periodic U) (3840*M) (by positivity) (fun t _=>circle_deriv5_bound U hU M hM hb t)
  unfold a
  exact HH.trans_eq (by ring)

#print axioms coeff_norm_bound5
#print axioms circleFunction_contDiff5
#print axioms angle_D4
#print axioms angle_D5
#print axioms circle_deriv5_bound
end HilbertSmoothNormBound5
