import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
open Filter Set Complex Metric
open scoped Topology
namespace HilbertStripDerivatives
set_option maxHeartbeats 1000000

theorem analytic_iterated (f : ℂ→ℂ) (z : ℂ) (A : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using A
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem im_diff_bound (z w : ℂ) (r : ℝ) (h : dist w z≤r) :
    |w.im-z.im|≤r := by
  rw [dist_eq_norm] at h
  exact (by simpa using Complex.abs_im_le_norm (w-z) : |w.im-z.im|≤‖w-z‖).trans h

theorem re_diff_bound (z w : ℂ) (r : ℝ) (h : dist w z≤r) :
    |w.re-z.re|≤r := by
  rw [dist_eq_norm] at h
  exact (by simpa using Complex.abs_re_le_norm (w-z) : |w.re-z.re|≤‖w-z‖).trans h

theorem abs_im_bound (z w : ℂ) (r : ℝ) (h : dist w z≤r) :
    |w.im|≤|z.im|+r := by
  calc
    _ = |(w.im-z.im)+z.im| := by ring_nf
    _ ≤ |w.im-z.im|+|z.im| := abs_add_le _ _
    _ ≤ _ := by linarith [im_diff_bound z w r h]

theorem abs_re_bound (z w : ℂ) (r : ℝ) (h : dist w z≤r) :
    |z.re|-r≤|w.re| := by
  have H : |z.re|≤|w.re-z.re|+|w.re| := by
    calc
      _ = |w.re-(w.re-z.re)| := by ring_nf
      _ ≤ _ := by simpa [add_comm] using abs_sub w.re (w.re-z.re)
  linarith [re_diff_bound z w r h]

theorem strip_deriv_exp (f : ℂ→ℂ) (d c : ℝ) (hd : 0<d) (hc : 0<c)
    (A : ∀ z : ℂ, |z.im| < d → AnalyticAt ℂ f z)
    (H : ∀ r : ℝ, 0 < r → r < d → ∃ C > 0, ∀ z : ℂ, |z.im| ≤ r →
      ‖f z‖≤C*Real.exp (-c*|z.re|)) (n : ℕ) :
    ∀ r : ℝ, 0 < r → r < d → ∃ C > 0, ∀ z : ℂ, |z.im| ≤ r →
      ‖iteratedDeriv n f z‖≤C*Real.exp (-c*|z.re|) := by
  induction n with
  | zero => simpa using H
  | succ n ih =>
    intro r hr hr'
    let s := (r+d)/2
    let R := (d-r)/2
    have hR : 0<R := by dsimp [R];linarith
    have hs : 0<s := by dsimp [s];linarith
    have hs' : s<d := by dsimp [s];linarith
    obtain ⟨C,hC,J⟩ := ih s hs hs'
    refine ⟨C*Real.exp (c*R)/R,by positivity,?_⟩
    intro z hz
    have hball : ∀ w∈closedBall z R, |w.im|≤s := by
      intro w hw
      rw [mem_closedBall] at hw
      have K := abs_im_bound z w R hw
      dsimp [s,R] at *
      linarith
    have hdiff : DifferentiableOn ℂ (iteratedDeriv n f) (closedBall z R) := by
      intro w hw
      exact (analytic_iterated f w (A _ ((hball w hw).trans_lt hs')) n).differentiableAt.differentiableWithinAt
    have hdcc : DiffContOnCl ℂ (iteratedDeriv n f) (ball z R) :=
      hdiff.diffContOnCl_ball (Subset.rfl)
    have hsphere : ∀ w∈sphere z R, ‖iteratedDeriv n f w‖≤C*Real.exp (-c*|z.re|+c*R) := by
      intro w hw
      have H1 := J w (hball w (sphere_subset_closedBall hw))
      refine H1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      have K := abs_re_bound z w R (mem_sphere.mp hw).le
      nlinarith
    have K := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdcc hsphere
    rw [iteratedDeriv_succ]
    refine K.trans_eq ?_
    rw [Real.exp_add]
    ring

theorem iterated_real_restrict (f : ℂ→ℂ) (A : ∀ x:ℝ, AnalyticAt ℂ f (x:ℂ)) (n : ℕ) :
    ∀ x:ℝ, iteratedDeriv n (fun t:ℝ=>f (t:ℂ)) x=iteratedDeriv n f (x:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ,iteratedDeriv_succ,show iteratedDeriv n (fun t:ℝ=>f (t:ℂ))=
      fun t:ℝ=>iteratedDeriv n f (t:ℂ) from funext ih]
    exact ((analytic_iterated f (x:ℂ) (A x) n).differentiableAt.hasDerivAt.comp_ofReal).deriv

#print axioms strip_deriv_exp
#print axioms iterated_real_restrict
end HilbertStripDerivatives
