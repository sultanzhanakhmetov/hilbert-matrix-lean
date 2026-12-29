import FourierC2Integrable
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set Complex Filter
open scoped Topology FourierTransform
namespace GreenSmoothSymbol

noncomputable def res (x : ℝ) : ℝ := (x^2+1/4)⁻¹
noncomputable def res1 (x : ℝ) : ℝ := -2*x*(res x)^2
noncomputable def res2 (x : ℝ) : ℝ := -2*(res x)^2+8*x^2*(res x)^3

theorem res_pos (x : ℝ) : 0<res x := by unfold res; positivity

theorem res_mem (x : ℝ) : res x∈Icc (0:ℝ) 4 := by
  refine ⟨(res_pos x).le,?_⟩
  unfold res
  rw [← one_div,div_le_iff₀ (by positivity : 0<x^2+1/4)]
  nlinarith [sq_nonneg x]

theorem res_hasDeriv (x : ℝ) : HasDerivAt res (res1 x) x := by
  have H := (((hasDerivAt_id x).pow 2).add_const (1/4:ℝ)).inv (show x^2+1/4≠0 by positivity)
  convert H using 1
  unfold res1 res
  simp
  field_simp [show x^2+1/4≠0 by positivity]
  <;> ring

theorem res1_hasDeriv (x : ℝ) : HasDerivAt res1 (res2 x) x := by
  have H := ((hasDerivAt_id x).const_mul (-2:ℝ)).mul ((res_hasDeriv x).pow 2)
  convert H using 1
  unfold res1 res2
  simp
  ring

theorem res_integrable : Integrable res := by
  have H := (integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹) (show (2:ℝ)≠0 by norm_num)).mpr
    integrable_inv_one_add_sq
  have H' := H.const_mul (4:ℝ)
  convert H' using 1
  funext x
  unfold res
  field_simp [show x^2+1/4≠0 by positivity,show 1+(2*x)^2≠0 by positivity]
  <;> ring

theorem abs_x_res_le (x : ℝ) : |x| * res x≤1 := by
  unfold res
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  nlinarith [sq_nonneg (|x| - 1/2),sq_abs x]

theorem x_sq_res_le (x : ℝ) : x^2*res x≤1 := by
  unfold res
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  linarith

theorem res1_bound (x : ℝ) : |res1 x|≤2*res x := by
  unfold res1
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (res x)),abs_of_nonpos (by norm_num : (-2:ℝ)≤0)]
  have H := mul_le_mul_of_nonneg_right (abs_x_res_le x) (mul_nonneg (by norm_num : 0≤(2:ℝ)) (res_pos x).le)
  linarith only [H]

theorem res2_bound (x : ℝ) : |res2 x|≤40*res x := by
  have hr := (res_pos x).le
  unfold res2
  have H0 := abs_add_le (-2*(res x)^2) (8*x^2*(res x)^3)
  rw [abs_of_nonpos (show -2*(res x)^2≤0 by nlinarith [sq_nonneg (res x)]),abs_of_nonneg (show 0≤8*x^2*(res x)^3 by positivity)] at H0
  have H1 := mul_le_mul_of_nonneg_right (x_sq_res_le x) (show 0≤8*(res x)^2 by positivity)
  have H2 := mul_le_mul_of_nonneg_right (res_mem x).2 (show 0≤10*res x by positivity)
  nlinarith only [H0,H1,H2]

theorem compact_bound (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 4)) :
    ∃ M : ℝ, 0≤M ∧ ∀ x∈Icc 0 4, |g x|≤M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hg.abs
  exact ⟨max M 0,le_max_right _ _,fun x hx => (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

noncomputable def sym (U : ℝ → ℝ) (x : ℝ) : ℂ := U (res x)

theorem sym_even (U : ℝ → ℝ) (x : ℝ) : sym U (-x)=sym U x := by
  unfold sym res
  rw [neg_sq]

theorem sym_regularity (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ContDiff ℝ 3 (sym U) := by
  have Hr : ContDiff ℝ 3 res := by
    unfold res
    apply ContDiff.inv (by fun_prop)
    intro x
    positivity
  have HC : ContDiffOn ℝ 3 (U∘res) univ :=
    hU.comp Hr.contDiffOn (fun x _ => res_mem x)
  rw [contDiffOn_univ] at HC
  exact Complex.ofRealCLM.contDiff.comp HC

theorem sym_integrable_derivatives (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (h0 : U 0=0) :
    Integrable (sym U) ∧ Integrable (deriv (sym U)) ∧ Integrable (deriv (deriv (sym U))) := by
  let U1 := derivWithin U (Icc 0 4)
  let U2 := derivWithin U1 (Icc 0 4)
  have Huniq : UniqueDiffOn ℝ (Icc (0:ℝ) 4) := uniqueDiffOn_Icc (by norm_num)
  have hU1 : ContDiffOn ℝ 2 U1 (Icc 0 4) := hU.derivWithin Huniq (by norm_num)
  have hU2 : ContDiffOn ℝ 1 U2 (Icc 0 4) := hU1.derivWithin Huniq (by norm_num)
  obtain ⟨M,hM,hMbound⟩ := compact_bound U1 hU1.continuousOn
  obtain ⟨K,hK,hKbound⟩ := compact_bound U2 hU2.continuousOn
  have hU0 (x : ℝ) (hx : x∈Icc 0 4) : |U x|≤M*x := by
    have H := (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_derivWithin_le
      (hU.differentiableOn (by norm_num))
      (fun y hy => by simpa [Real.norm_eq_abs,U1] using hMbound y hy)
      (by norm_num : (0:ℝ)∈Icc 0 4) hx
    simpa [h0,Real.norm_eq_abs,abs_of_nonneg hx.1] using H
  have E1 (x : ℝ) : deriv (fun x => U (res x)) x=U1 (res x)*res1 x := by
    have H := ((hU.differentiableOn (by norm_num) (res x) (res_mem x)).hasDerivWithinAt).comp_hasDerivAt x
      (res_hasDeriv x) (Eventually.of_forall res_mem)
    exact H.deriv
  have E2 (x : ℝ) : deriv (fun x => U1 (res x)*res1 x) x =
      U2 (res x)*(res1 x)^2+U1 (res x)*res2 x := by
    have H := ((hU1.differentiableOn (by norm_num) (res x) (res_mem x)).hasDerivWithinAt).comp_hasDerivAt x
      (res_hasDeriv x) (Eventually.of_forall res_mem)
    have HH := (H.mul (res1_hasDeriv x)).deriv
    convert HH using 1 <;> simp [U2,Function.comp_def] <;> ring
  have Ec (g : ℝ → ℝ) (hg : Differentiable ℝ g) (x : ℝ) :
      deriv (fun x => (g x:ℂ)) x = ((deriv g x:ℝ):ℂ) := by
    have H := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg x).hasDerivAt
    simpa using H.deriv
  have hreg := sym_regularity U hU
  have h1 : Differentiable ℝ (fun x => U (res x)) := by
    intro x
    exact (((hU.differentiableOn (by norm_num) (res x) (res_mem x)).hasDerivWithinAt).comp_hasDerivAt x
      (res_hasDeriv x) (Eventually.of_forall res_mem)).differentiableAt
  have h2 : Differentiable ℝ (fun x => U1 (res x)*res1 x) := by
    intro x
    exact ((((hU1.differentiableOn (by norm_num) (res x) (res_mem x)).hasDerivWithinAt).comp_hasDerivAt x
      (res_hasDeriv x) (Eventually.of_forall res_mem)).mul (res1_hasDeriv x)).differentiableAt
  have Hsym1 : deriv (sym U) = fun x => ((U1 (res x)*res1 x:ℝ):ℂ) := by
    funext x
    unfold sym
    rw [Ec _ h1,E1]
  have Hsym2 : deriv (deriv (sym U)) = fun x => ((U2 (res x)*(res1 x)^2+U1 (res x)*res2 x:ℝ):ℂ) := by
    rw [Hsym1]
    funext x
    rw [Ec _ h2,E2]
  refine ⟨?_,?_,?_⟩
  · apply Integrable.mono' (res_integrable.const_mul M) hreg.continuous.aestronglyMeasurable
    filter_upwards with x
    unfold sym
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hU0 _ (res_mem x)
  · apply Integrable.mono' (res_integrable.const_mul (2*M)) (show ContDiff ℝ 2 (deriv (sym U)) from hreg.deriv').continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Hsym1,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hMbound _ (res_mem x)) (res1_bound x) (abs_nonneg _) hM).trans_eq (by ring)
  · apply Integrable.mono' (res_integrable.const_mul (16*K+40*M)) (show ContDiff ℝ 1 (deriv (deriv (sym U))) from (show ContDiff ℝ 2 (deriv (sym U)) from hreg.deriv').deriv').continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Hsym2,Complex.norm_real,Real.norm_eq_abs]
    have H := abs_add_le (U2 (res x)*(res1 x)^2) (U1 (res x)*res2 x)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (res1 x)),abs_mul] at H
    have Hr : (res1 x)^2≤16*res x := by
      have H1 := pow_le_pow_left₀ (abs_nonneg _) (res1_bound x) 2
      rw [sq_abs] at H1
      nlinarith [mul_nonneg (res_pos x).le (sub_nonneg.mpr (res_mem x).2)]
    exact H.trans ((add_le_add (mul_le_mul (hKbound _ (res_mem x)) Hr (sq_nonneg _) hK)
      (mul_le_mul (hMbound _ (res_mem x)) (res2_bound x) (abs_nonneg _) hM)).trans_eq (by ring))

theorem sym_fourier_integrable (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    Integrable (𝓕 (sym U)) := by
  obtain ⟨H0,H1,H2⟩ := sym_integrable_derivatives U hU h0
  have H := sym_regularity U hU
  exact FourierC2Integrable.fourier_integrable_of_C2 _ H0 (H.differentiable (by norm_num))
    ((show ContDiff ℝ 2 (deriv (sym U)) from H.deriv').differentiable (by norm_num)) H1 H2

#print axioms res_integrable
#print axioms sym_integrable_derivatives
#print axioms sym_fourier_integrable
end GreenSmoothSymbol
