import LogEmbeddingVBound
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform ContDiff ENNReal InnerProductSpace
namespace LogEmbeddingVIdentify
open LogEmbeddingVPair LogEmbeddingVBound LogEmbeddingHilbert LogEmbeddingFunctional
open ReferenceSymbolAnalytic ScalarFourierPairing
set_option maxHeartbeats 1800000

theorem smoothCompact_fourier (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (𝓕 (CF g)) := by
  have H : ContDiff ℝ ∞ (CF g) := Complex.ofRealCLM.contDiff.comp hg
  have Hc : HasCompactSupport (CF g) := hc.comp_left (by simp : (fun t : ℝ => (t:ℂ)) 0=0)
  obtain ⟨hD,hD1⟩ := contDiff_infty_iff_deriv.mp H
  obtain ⟨hD',hD2⟩ := contDiff_infty_iff_deriv.mp hD1
  exact FourierC2Integrable.fourier_integrable_of_C2 _ (H.continuous.integrable_of_hasCompactSupport Hc)
    hD hD' (hD1.continuous.integrable_of_hasCompactSupport Hc.deriv)
    (hD2.continuous.integrable_of_hasCompactSupport Hc.deriv.deriv)

theorem inner_toLp_ae (x : H) (g : ℝ→ℝ) (hg : MemLp g 2 volume) :
    ⟪x,hg.toLp g⟫_ℝ=∫ t : ℝ,g t*x t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with t ht
  simp [ht,mul_comm]

theorem slim_v_L1 (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H)
    (hx : Integrable (x:ℝ→ℝ)) : ⇑(slim α hα (U a) x)=ᵐ[volume] convV a (⇑x) := by
  have Hc := convV_memLp a (⇑x) hx
  have H : ⇑(slim α hα (U a) x)=ᵐ[volume] ⇑(Hc.toLp (convV a (⇑x))) := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
      (Lp.memLp _ |>.locallyIntegrable (by norm_num))
    intro g hg hgc
    have hglp : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    have Hp := slim_v_pair a α ha hα x (hglp.toLp g) g hx (hg.continuous.integrable_of_hasCompactSupport hgc)
      hg.continuous (smoothCompact_fourier g hg hgc) hglp.coeFn_toLp Hc
    rw [inner_toLp_ae,inner_toLp_ae] at Hp
    simpa [smul_eq_mul] using Hp
  exact H.trans Hc.coeFn_toLp

#print axioms smoothCompact_fourier
#print axioms slim_v_L1
end LogEmbeddingVIdentify
