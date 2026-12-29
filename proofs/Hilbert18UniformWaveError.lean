import Hilbert18StripJets
import HilbertActualWaveError
import HilbertWaveLocalSmooth
import HilbertCutErrorBound
import HilbertAmplitudeCommon
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18UniformWaveError
open HilbertComplexError HilbertWaveLocalSmooth HilbertCutErrorBound HilbertAmplitudeCommon HilbertReflectedPole HilbertAmplitudeDerivatives HilbertPolyExpIntegrable HilbertFourierIBP
set_option maxHeartbeats 1000000

open Hilbert18StripJets HilbertActualWaveError
theorem actual_errors_uniform (α Pmax : ℝ) (hα : 1/2≤α) (hmax:0≤Pmax) (ref : Bool) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ a∈Icc 0 Pmax,∀ j≥n,∀ l≥n,∀ r s : Bool,∀ T:ℝ,
      (1+|T|)^5*‖oscFT (cutError n (E α j r) (E α l s)
        (fun x:ℝ=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ))) T‖≤K/(n:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := local_bounds α hα
  obtain ⟨B,hB,HB⟩ := keepC_bound
  let A : ℝ→ℝ→ℂ := fun a x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
  have hA (a:ℝ) : ContDiff ℝ 5 (A a) := by
    cases ref
    · exact (Wc_smooth a).of_le (by simp)
    · exact (reflected_smooth a (α-1/2) (by linarith)).of_le (by simp)
  have HAA : ∃ D>0,∀ a∈Icc 0 Pmax,∀ x:ℝ,∀ j≤5, ‖iteratedDeriv j (A a) x‖≤D*Real.exp (-(Real.pi/2)*|x|) := by
    cases ref
    · exact Wc_common_uniform Pmax hmax
    · exact reflected_common_uniform Pmax (α-1/2) hmax (by linarith)
  obtain ⟨D,hD,HA⟩ := HAA
  let I := ∫ x:ℝ,major 15 (Real.pi/2) x
  have hI : 0≤I := integral_nonneg (fun x=>by unfold major;positivity)
  let K := 1+65536*(2*C+32*C^2)*B*D*I
  refine ⟨K,by dsimp [K];positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn a ha j hj l hl r s T
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have J := cutError_fourier B hB HB n hn (n:ℝ) C D (Real.pi/2) hnR hC.le hD.le (by positivity)
    (E α j r) (E α l s) (A a) (hA a)
    (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
    (fun x hx=>(Hn j hj r x hx).2) (fun x hx=>(Hn l hl s x hx).2) (HA a ha) T
  exact J.trans (div_le_div_of_nonneg_right (by dsimp [K,I];linarith) (by positivity))


#print axioms actual_errors_uniform
end Hilbert18UniformWaveError
