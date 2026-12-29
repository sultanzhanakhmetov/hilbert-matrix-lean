import Hilbert18NearJets
import HilbertFlatTaylorDerivatives
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter
open scoped Topology
namespace Hilbert18UniformFlatRate
open Hilbert18NearJets Hilbert18UniformFlat Hilbert18JetAlgebra
open HilbertWFlat HilbertFlatTaylorDerivatives
set_option maxHeartbeats 1000000

theorem W_smooth_near (A:ℝ) (hA:0≤A) :
    ∃ r>0,r<1 ∧ ∀ a∈Icc 0 A,∀ n:ℕ,ContDiffOn ℝ n (Wspec a) (Iio r) := by
  obtain ⟨r,hr,hr1,H⟩:=uniform_denom_near A hA
  refine ⟨r,hr,hr1,?_⟩
  intro a ha n
  have HF : ContDiffOn ℝ n (flatW a) (Iio r) := by
    intro u hu
    exact ((flat_joint_smoothAt (a,u) (hu.trans hr1) ((by norm_num : (0:ℝ)<1/2).trans_le (H a ha u hu)).ne' n).comp u (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  exact HF.congr (fun u hu=>flat_eq_nonnegative a u ha.1 (hu.trans hr1) ((by norm_num : (0:ℝ)<1/2).trans_le (H a ha u hu)))

theorem W_deriv_uniform_power (A r : ℝ) (hA:0≤A) (hr:0<r) (hr1:r<1)
    (H : ∀ a∈Icc 0 A,∀ n:ℕ,ContDiffOn ℝ n (Wspec a) (Iio r))
    (j p:ℕ) : ∃ C≥0,∀ a∈Icc 0 A,∀ ρ∈Ioo 0 r,∀ u∈Icc 0 ρ,
      |iteratedDeriv j (Wspec a) u|≤C*ρ^p := by
  induction p generalizing j with
  | zero =>
    obtain ⟨C,hC,HC⟩:=(W_UB A hA).2 j
    refine ⟨C,hC,?_⟩
    intro a ha ρ hρ u hu
    have Hb:=HC a ha u ⟨hu.1,by linarith [hu.2,hρ.2]⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] at Hb
    simpa using Hb
  | succ p ih =>
    obtain ⟨C,hC,HC⟩:=ih (j+1)
    refine ⟨C,hC,?_⟩
    intro a ha ρ hρ u hu
    have Hzero : ∀ x≤0,Wspec a x=0 := fun x hx=>by simp [Wspec,hx]
    obtain ⟨Hs,Hz⟩:=derivative_flat (Wspec a) r hr j 1 (H a ha _) Hzero
    have Hd (x:ℝ) (hx:x∈Icc 0 ρ) :
        HasDerivWithinAt (iteratedDeriv j (Wspec a)) (iteratedDeriv (j+1) (Wspec a) x) (Icc 0 ρ) x := by
      rw [iteratedDeriv_succ]
      exact ((Hs.contDiffAt (Iio_mem_nhds (hx.2.trans_lt hρ.2))).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
    have HB := norm_image_sub_le_of_norm_deriv_le_segment' Hd
      (C:=C*ρ^p) (fun x hx=>by rw [Real.norm_eq_abs];exact HC a ha ρ hρ x ⟨hx.1,hx.2.le⟩) u hu
    rw [Hz 0 le_rfl,sub_zero,Real.norm_eq_abs,sub_zero] at HB
    exact HB.trans (by rw [pow_succ]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hC (pow_nonneg hρ.1.le p)))

theorem W_deriv_uniform_rate (A:ℝ) (hA:0≤A) (j p:ℕ) :
    ∀ᶠ ρ:ℝ in 𝓝[>] (0:ℝ),∀ a∈Icc 0 A,∀ u∈Icc 0 ρ, |iteratedDeriv j (Wspec a) u|≤ρ^p := by
  obtain ⟨r,hr,hr1,H⟩:=W_smooth_near A hA
  obtain ⟨C,hC,HC⟩:=W_deriv_uniform_power A r hA hr hr1 H j (p+1)
  let δ:=min r (C+1)⁻¹
  have hδ:0<δ:=lt_min hr (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ρ hρ hρδ a ha u hu
  have hρ0:0<ρ:=hρ
  have hρr:ρ<r:=hρδ.trans_le (min_le_left _ _)
  have hρC:ρ≤(C+1)⁻¹:=hρδ.le.trans (min_le_right _ _)
  have HCρ : C*ρ≤1 := by
    have H1:ρ*(C+1)≤1:=(le_div_iff₀ (by positivity : 0<C+1)).mp (by simpa only [one_div] using hρC)
    nlinarith
  calc
    _ ≤ C*ρ^(p+1) := HC a ha ρ ⟨hρ0,hρr⟩ u hu
    _ = (C*ρ)*ρ^p := by rw [pow_succ];ring
    _ ≤ ρ^p := by simpa using mul_le_mul_of_nonneg_right HCρ (pow_nonneg hρ0.le p)

#print axioms W_smooth_near
#print axioms W_deriv_uniform_power
#print axioms W_deriv_uniform_rate
end Hilbert18UniformFlatRate
