import Hilbert18UniformEvaluationStrong
import Hilbert18MainWaveJets
import HilbertOscillatoryPairing
import HilbertSquareSampling
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Hilbert18LeadingBound
open Hilbert18UniformWave Hilbert18UniformWaveAll Hilbert18WaveScale Hilbert18MainWaveJets HilbertOscillatoryPairing HilbertSquareSampling
theorem integral_bound (α A δ D:ℝ) (hα:1/2≤α) (hA:0<A) (hδ:0<δ) (hD:0≤D) :
    ∃ C>0,∀ a∈Icc 0 A,∀ L≥0,∀ q:ℝ→ℝ,
    (∀ t≥0, |q t|≤D*Real.exp (-δ*t)) →
    |∫ t in Ioi (0:ℝ),mainWave α a (L+t)*q t|≤C*waveScale α a L := by
  obtain ⟨K,hK,HK⟩:=mainWave_bound α A hα
  refine ⟨1+K*D*(1+2/δ)*(2/δ),by positivity,?_⟩
  intro a ha L hL q Hq
  let S:=waveScale α a L
  have hS:0≤S:=(by norm_num : (0:ℝ)≤1).trans (waveScale_ge_one α a _ ha.1 hL)
  let M:=K*D*S*(1+2/δ)
  have hM:0≤M:=by dsimp [M];positivity
  have H (t:ℝ) (ht:0≤t): |mainWave α a (L+t)*q t|≤M*Real.exp (-(δ/2)*t) := by
    rw [abs_mul]
    have Hw:|mainWave α a (L+t)|≤K*(S*(1+t)) := (HK a ha (L+t) (by linarith)).trans (mul_le_mul_of_nonneg_left (waveScale_product α a L t ha.1 hL ht) hK.le)
    calc
      _ ≤ (K*(S*(1+t)))*(D*Real.exp (-δ*t)):=mul_le_mul Hw (Hq t ht) (abs_nonneg _) (by positivity)
      _ = K*D*S*((1+t)*Real.exp (-δ*t)):=by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (linear_decay_absorb δ t hδ ht) (show 0≤K*D*S by positivity)).trans_eq (by dsimp [M];ring)
  have HI := (integrableOn_exp_mul_Ioi (show -(δ/2)<0 by linarith) (0:ℝ)).const_mul M
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0:ℝ),M*Real.exp (-(δ/2)*t) := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _=>abs_nonneg _)) HI
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>H t (mem_Ioi.mp ht).le)
    _ = M*(2/δ) := by rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(δ/2)<0)];simp
    _ ≤ _ := by dsimp [M];nlinarith
#print axioms integral_bound
end Hilbert18LeadingBound
