import GreenSmoothFunctional
import FourierC3Bound
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal InnerProductSpace
namespace HilbertSmoothNormBound
open GreenSmoothFunctional GreenTraceShift GreenChebyshev DualHahnHilbertBasis InfiniteGreenSpectral
set_option maxHeartbeats 1000000

theorem smoothOp_norm_bound (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (M : ℝ) (hM : 0≤M) (hb : ∀ u∈Icc (0:ℝ) 4, |U u|≤M) :
    ‖smoothOp α ha U‖≤M := by
  let C : ℝ≥0 := ⟨M,hM⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have H : ‖(hilbertBasis α ha).repr.symm (smoothOp α ha U x)‖ ≤
      (C:ℝ)*‖(hilbertBasis α ha).repr.symm x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [smoothOp_spectral α ha U hU x] with y hy
    rw [hy,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb (R y) ⟨(R_bounds y).1,(R_bounds y).2⟩) (abs_nonneg _)
  simpa [C] using H

theorem angle_deriv : deriv angleArg = fun t=> -2*Real.sin t := by
  funext t
  unfold angleArg
  have H := ((Real.hasDerivAt_cos t).const_mul (2:ℝ)).const_add 2
  convert H.deriv using 1 <;> ring

theorem angle_deriv2 : deriv (deriv angleArg)=fun t=> -2*Real.cos t := by
  rw [angle_deriv]
  funext t
  exact ((Real.hasDerivAt_sin t).const_mul (-2:ℝ)).deriv

theorem angle_deriv3 : deriv (deriv (deriv angleArg))=fun t=>2*Real.sin t := by
  rw [angle_deriv2]
  funext t
  have H := (Real.hasDerivAt_cos t).const_mul (-2:ℝ)
  convert H.deriv using 1 <;> ring

theorem angle_D1_bound (t : ℝ) : |deriv angleArg t|≤2 := by
  rw [angle_deriv,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)]
  nlinarith [abs_le.2 ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩]
theorem angle_D2_bound (t : ℝ) : |iteratedDeriv 2 angleArg t|≤2 := by
  rw [show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one,angle_deriv2,abs_mul,abs_of_neg (by norm_num : (-2:ℝ)<0)]
  nlinarith [abs_le.2 ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩]
theorem angle_D3_bound (t : ℝ) : |iteratedDeriv 3 angleArg t|≤2 := by
  rw [show (3:ℕ)=2+1 by norm_num,iteratedDeriv_succ,show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one,angle_deriv3,abs_mul,abs_of_pos (by norm_num : (2:ℝ)>0)]
  nlinarith [abs_le.2 ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩]

theorem circle_deriv3_bound (U : ℝ→ℝ) (hU : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 3 U u)
    (M : ℝ) (hM : 0≤M) (hb : ∀ u∈Icc (0:ℝ) 4, ∀ j≤3, |iteratedDeriv j U u|≤M) :
    ∀ θ : ℝ, ‖deriv (deriv (deriv (circleFunction U))) θ‖≤22*M := by
  intro θ
  have hg := hU (angleArg θ) (angleArg_mem θ)
  have hf : ContDiffAt ℝ 3 angleArg θ := by unfold angleArg; fun_prop
  have HE := iteratedDeriv_scomp_three hg hf
  have HC : ContDiffAt ℝ 3 (U∘angleArg) θ := hg.comp θ hf
  have HL : iteratedDeriv 3 (circleFunction U) θ=((iteratedDeriv 3 (U∘angleArg) θ:ℝ):ℂ) := by
    change iteratedDeriv 3 (Complex.ofRealCLM ∘ (U∘angleArg)) θ=_
    rw [iteratedDeriv_eq_iteratedFDeriv,(Complex.ofRealCLM).iteratedFDeriv_comp_left HC le_rfl,iteratedDeriv_eq_iteratedFDeriv]
    rfl
  have Hderiv : iteratedDeriv 3 (circleFunction U) θ=deriv (deriv (deriv (circleFunction U))) θ := by
    rw [show (3:ℕ)=2+1 by norm_num,iteratedDeriv_succ,show (2:ℕ)=1+1 by norm_num,iteratedDeriv_succ,iteratedDeriv_one]
  rw [← Hderiv,HL,Complex.norm_real,Real.norm_eq_abs,HE]
  simp only [smul_eq_mul,nsmul_eq_mul]
  have H1 := hb _ (angleArg_mem θ) 1 (by decide)
  rw [iteratedDeriv_one] at H1
  have H2 := hb _ (angleArg_mem θ) 2 (by decide)
  have H3 := hb _ (angleArg_mem θ) 3 (by decide)
  have Ha := angle_D1_bound θ
  have Hb := angle_D2_bound θ
  have Hc := angle_D3_bound θ
  calc
    _ ≤ |deriv angleArg θ^3*iteratedDeriv 3 U (angleArg θ)|+
      |(3:ℝ)*(iteratedDeriv 2 angleArg θ*(deriv angleArg θ*iteratedDeriv 2 U (angleArg θ)))|+
      |iteratedDeriv 3 angleArg θ*deriv U (angleArg θ)| := by
        exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ 2^3*M+3*(2*(2*M))+2*M := by
      simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : 0≤(3:ℝ))]
      gcongr
    _ = _ := by ring

theorem coeff_norm_bound (U : ℝ→ℝ) (hU : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 3 U u)
    (M : ℝ) (hM : 0≤M) (hb : ∀ u∈Icc (0:ℝ) 4, ∀ j≤3, |iteratedDeriv j U u|≤M) :
    (∑' n, |a U n| *((n:ℝ)+1)^2)≤44*M*Real.sqrt FourierC3Bound.reciprocalSquareSum := by
  have H : ContDiffOn ℝ 3 U (Icc 0 4) := fun u hu=>(hU u hu).contDiffWithinAt
  have HH := FourierC3Bound.cosineCoeff_bound (circleFunction U) (circleFunction_contDiff U H)
    (circleFunction_periodic U) (22*M) (by positivity) (fun t _=>circle_deriv3_bound U hU M hM hb t)
  unfold a
  exact HH.trans_eq (by ring)

#print axioms smoothOp_norm_bound
#print axioms circle_deriv3_bound
#print axioms coeff_norm_bound
end HilbertSmoothNormBound
