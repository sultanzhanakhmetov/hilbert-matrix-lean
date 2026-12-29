import Hilbert18UniformFlatRate
import HilbertCriticalOmitted5
open Filter Set Finset
open scoped Topology
namespace Hilbert18UniformOmitRate
open Hilbert18NearJets Hilbert18UniformFlatRate HilbertWFlat HilbertScaledCutoff HilbertLocalProduct HilbertScaledCutoff5
set_option maxHeartbeats 1500000

theorem omitted_rate5_uniform (A : ℝ) (hA : 0≤A) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ a∈Icc (0:ℝ) A,∀ u∈Icc (0:ℝ) 4,∀ j≤5,
      |iteratedDeriv j (omitted (Wspec a) ρ) u|≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := bump_deriv_bound5
  refine ⟨32*M,by positivity,?_⟩
  intro p
  have H0 := W_deriv_uniform_rate A hA 0 (p+5)
  have H1 := W_deriv_uniform_rate A hA 1 (p+5)
  have H2 := W_deriv_uniform_rate A hA 2 (p+5)
  have H3 := W_deriv_uniform_rate A hA 3 (p+5)
  have H4 := W_deriv_uniform_rate A hA 4 (p+5)
  have H5 := W_deriv_uniform_rate A hA 5 (p+5)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),H0,H1,H2,H3,H4,H5] with ρ hρ hρ1 H0' H1' H2' H3' H4' H5'
  have hp0 : 0<ρ := hρ
  have hp1 : ρ≤1 := le_of_lt (show ρ<1 from hρ1)
  intro a ha u hu j hj
  let f := Wspec a
  by_cases h : ρ<u
  · rw [omitted_at_zero_outside (Wspec a) ρ u hp0 h j,abs_zero]; positivity
  · have Hu : u∈Icc (0:ℝ) ρ := ⟨hu.1,le_of_not_gt h⟩
    have Hf : ContDiffAt ℝ j f u := (W_UB A hA).1 a ha u hu j
    have Hg := (cutoff_smooth ρ j).contDiffAt (x:=u)
    have Hfb : ∀ i≤j, ‖iteratedDeriv i f u‖≤ρ^(p+5) := by
      intro i hi
      have hi3 : i≤5 := hi.trans hj
      rw [Real.norm_eq_abs]
      interval_cases i
      · exact H0' a ha u Hu
      · exact H1' a ha u Hu
      · exact H2' a ha u Hu
      · exact H3' a ha u Hu
      · exact H4' a ha u Hu
      · exact H5' a ha u Hu
    have Hgb : ∀ i≤j, ‖iteratedDeriv i (cutoff ρ) u‖≤M*(ρ⁻¹)^5 := by
      intro i hi
      rw [Real.norm_eq_abs]
      exact cutoff_bound5 ρ hp0 hp1 M hM HM u Hu i (hi.trans hj)
    have HB := local_mul_deriv_bound f (cutoff ρ) u j Hf Hg _ _ (by positivity) (by positivity) Hfb Hgb
    change ‖iteratedDeriv j (omitted (Wspec a) ρ) u‖≤_ at HB
    rw [Real.norm_eq_abs] at HB
    apply HB.trans
    have Hpow : (2:ℝ)^j≤32 := by interval_cases j <;> norm_num
    calc
      _ ≤ 32*ρ^(p+5)*(M*(ρ⁻¹)^5) := by gcongr
      _ = _ := by rw [pow_add]; field_simp [hp0.ne'] <;> ring



#print axioms omitted_rate5_uniform
end Hilbert18UniformOmitRate
