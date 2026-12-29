import Hilbert18ComplexJoint
import HilbertAmplitudeCommon
open Filter Set Complex Metric Finset
open scoped Topology
namespace Hilbert18StripJets
open HilbertStripDerivatives Hilbert18ComplexJoint HilbertAnalyticAmplitude HilbertReflectedPole HilbertAmplitudeDerivatives
set_option maxHeartbeats 1500000
theorem strip_deriv_exp_uniform (P: Set ℝ) (f : ℝ→ℂ→ℂ) (d c : ℝ) (hd : 0<d) (hc : 0<c)
    (A : ∀ a∈P,∀ z : ℂ, |z.im| < d → AnalyticAt ℂ (f a) z)
    (H : ∀ r : ℝ, 0 < r → r < d → ∃ C > 0, ∀ a∈P,∀ z : ℂ, |z.im| ≤ r →
      ‖f a z‖≤C*Real.exp (-c*|z.re|)) (n : ℕ) :
    ∀ r : ℝ, 0 < r → r < d → ∃ C > 0, ∀ a∈P,∀ z : ℂ, |z.im| ≤ r →
      ‖iteratedDeriv n (f a) z‖≤C*Real.exp (-c*|z.re|) := by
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
    intro a ha z hz
    have hball : ∀ w∈closedBall z R, |w.im|≤s := by
      intro w hw
      rw [mem_closedBall] at hw
      have K := abs_im_bound z w R hw
      dsimp [s,R] at *
      linarith
    have hdiff : DifferentiableOn ℂ (iteratedDeriv n (f a)) (closedBall z R) := by
      intro w hw
      exact (analytic_iterated (f a) w (A a ha _ ((hball w hw).trans_lt hs')) n).differentiableAt.differentiableWithinAt
    have hdcc : DiffContOnCl ℂ (iteratedDeriv n (f a)) (ball z R) :=
      hdiff.diffContOnCl_ball (Subset.rfl)
    have hsphere : ∀ w∈sphere z R, ‖iteratedDeriv n (f a) w‖≤C*Real.exp (-c*|z.re|+c*R) := by
      intro w hw
      have H1 := J a ha w (hball w (sphere_subset_closedBall hw))
      refine H1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
      have K := abs_re_bound z w R (mem_sphere.mp hw).le
      nlinarith
    have K := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdcc hsphere
    rw [iteratedDeriv_succ]
    refine K.trans_eq ?_
    rw [Real.exp_add]
    ring


theorem Wc_derivs_uniform (A:ℝ) (hA:0≤A) (n:ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ x:ℝ,‖iteratedDeriv n (fun t:ℝ=>Wc a (t:ℂ)) x‖≤C*Real.exp (-(Real.pi/2)*|x|) := by
  obtain ⟨C,hC,H⟩:=strip_deriv_exp_uniform (Icc 0 A) Wc (1/2) (Real.pi/2) (by norm_num) (by positivity)
    (fun a ha=>Wc_analytic a) (fun r hr hr'=>Wc_closed_strip_uniform A r hA hr hr') n (1/4) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro a ha x
  rw [iterated_real_restrict _ (fun x=>Wc_analytic a (x:ℂ) (by norm_num))]
  simpa using H a ha (x:ℂ) (by norm_num)

theorem reflected_derivs_uniform (A b:ℝ) (hA:0≤A) (hb:0≤b) (n:ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ x:ℝ,‖iteratedDeriv n (fun t:ℝ=>reflected a b (t:ℂ)) x‖≤C*Real.exp (-(Real.pi/2)*|x|) := by
  have hd:=stripWidth_pos b hb
  obtain ⟨C,hC,H⟩:=strip_deriv_exp_uniform (Icc 0 A) (fun a=>reflected a b) (stripWidth b) (Real.pi/2) hd (by positivity)
    (fun a ha=>reflected_strip_analytic a b hb) (fun r hr hr'=>reflected_closed_strip_uniform A b r hA hb hr hr') n
    (stripWidth b/2) (by positivity) (by linarith)
  refine ⟨C,hC,?_⟩
  intro a ha x
  rw [iterated_real_restrict _ (fun x=>reflected_strip_analytic a b hb (x:ℂ) (by simpa using hd))]
  simpa using H a ha (x:ℂ) (by simp;positivity)

theorem common_bound_uniform (P:Set ℝ) (f:ℝ→ℝ→ℂ) (c:ℝ) (m:ℕ)
    (H:∀ j:ℕ,∃ C>0,∀ a∈P,∀ x:ℝ,‖iteratedDeriv j (f a) x‖≤C*Real.exp (-c*|x|)) :
    ∃ D>0,∀ a∈P,∀ x:ℝ,∀ j≤m,‖iteratedDeriv j (f a) x‖≤D*Real.exp (-c*|x|) := by
  choose C hC HC using H
  let D:=1+∑ j∈range (m+1),C j
  refine ⟨D,by dsimp [D];linarith [Finset.sum_nonneg (s:=range (m+1)) (fun j _=>(hC j).le)],?_⟩
  intro a ha x j hj
  have HH:C j≤∑ k∈range (m+1),C k:=single_le_sum (fun k _=>(hC k).le) (mem_range.mpr (by omega))
  exact (HC j a ha x).trans (mul_le_mul_of_nonneg_right (show C j≤D by dsimp [D];linarith) (Real.exp_pos _).le)

theorem Wc_common_uniform (A:ℝ) (hA:0≤A) :
    ∃ D>0,∀ a∈Icc 0 A,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (fun x:ℝ=>Wc a (x:ℂ)) x‖≤D*Real.exp (-(Real.pi/2)*|x|) :=
  common_bound_uniform _ _ _ 5 (Wc_derivs_uniform A hA)

theorem reflected_common_uniform (A b:ℝ) (hA:0≤A) (hb:0≤b) :
    ∃ D>0,∀ a∈Icc 0 A,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (fun x:ℝ=>reflected a b (x:ℂ)) x‖≤D*Real.exp (-(Real.pi/2)*|x|) :=
  common_bound_uniform _ _ _ 5 (reflected_derivs_uniform A b hA hb)
#print axioms strip_deriv_exp_uniform
#print axioms Wc_derivs_uniform
#print axioms reflected_derivs_uniform
#print axioms common_bound_uniform
#print axioms Wc_common_uniform
#print axioms reflected_common_uniform
end Hilbert18StripJets
