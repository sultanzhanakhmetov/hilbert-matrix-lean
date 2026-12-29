import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic
open Filter Set
open scoped Topology
namespace HilbertFlatTaylor
set_option maxHeartbeats 1000000

theorem iteratedDerivWithin_zero_fun (n : ℕ) (S : Set ℝ) :
    iteratedDerivWithin n (fun _ : ℝ=> (0:ℝ)) S=fun _=>0 := by
  induction n with
  | zero => rw [iteratedDerivWithin_zero]
  | succ n ih =>
    funext x
    rw [iteratedDerivWithin_succ,ih]
    simp [show (fun _ : ℝ => (0:ℝ))=Function.const ℝ 0 from rfl]

theorem flat_deriv_zero (f : ℝ→ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f 0) (hz : ∀ x≤0, f x=0) :
    iteratedDeriv n f 0=0 := by
  have HH : (0:ℝ)∈Iic (0:ℝ) := by simp
  have HD : UniqueDiffOn ℝ (Iic (0:ℝ)) := uniqueDiffOn_Iic _
  rw [← iteratedDerivWithin_eq_iteratedDeriv HD hf HH]
  have he : EqOn f (fun _ : ℝ=> (0:ℝ)) (Iic 0) := fun x hx=>hz x hx
  have H := (iteratedDerivWithin_congr (n:=n) he) HH
  rw [iteratedDerivWithin_zero_fun] at H
  exact H

theorem flat_power_littleO (f : ℝ→ℝ) (r : ℝ) (hr : 0<r) (n : ℕ)
    (hf : ContDiffOn ℝ n f (Iio r)) (hz : ∀ x≤0,f x=0) :
    f =o[𝓝 (0:ℝ)] (fun x : ℝ=>x^n) := by
  have H0 : (0:ℝ)∈Iio r := hr
  have H := taylor_isLittleO (convex_Iio r) H0 hf
  have HE (x : ℝ) : taylorWithinEval f n (Iio r) 0 x=0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : (k:ℕ)≤n := by exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have HC : ContDiffAt ℝ k f 0 := (hf.of_le (by exact_mod_cast hkn)).contDiffAt (Iio_mem_nhds hr)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iio _) HC H0,flat_deriv_zero f k HC hz,smul_zero]
  simp_rw [HE,sub_zero] at H
  rw [nhdsWithin_eq_nhds.2 (Iio_mem_nhds hr)] at H
  exact H

theorem flat_small_uniform (f : ℝ→ℝ) (r : ℝ) (hr : 0<r) (n : ℕ)
    (hf : ContDiffOn ℝ n f (Iio r)) (hz : ∀ x≤0,f x=0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ), ∀ u∈Icc (0:ℝ) ρ, |f u|≤ρ^n := by
  have H := (flat_power_littleO f r hr n hf hz).bound zero_lt_one
  rw [Metric.eventually_nhds_iff] at H
  obtain ⟨δ,hδ,Hδ⟩ := H
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),self_mem_nhdsWithin] with ρ hρ hρ0
  intro u hu
  have H1 := Hδ (show dist u 0<δ from by rw [Real.dist_eq,sub_zero,abs_of_nonneg hu.1];exact hu.2.trans_lt hρ)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (pow_nonneg hu.1 _)] at H1
  exact H1.trans (pow_le_pow_left₀ hu.1 hu.2 _)

#print axioms flat_deriv_zero
#print axioms flat_power_littleO
#print axioms flat_small_uniform
end HilbertFlatTaylor
