import Hilbert18StripJets
import HilbertWaveTermComparison
import HilbertWaveEntryIntegral
import HilbertLeadingCutoffError
import HilbertReflectedTailPhase
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18UniformTermIntegral
open HilbertWaveEntryIntegral HilbertWaveEntryPointwise HilbertActualWaveError HilbertWaveErrorProduct
  HilbertCutErrorBound HilbertFourierIBP HilbertLeadingCutoffError HilbertReflectedPole HilbertAmplitudeCommon
  HilbertAmplitudeDerivatives HilbertPolyExpIntegrable HilbertReflectedTailPhase
set_option maxHeartbeats 1000000

open Hilbert18StripJets HilbertWaveTermComparison
theorem actual_term_integral_uniform (α Pmax : ℝ) (hα : 1/2≤α) (hmax:0≤Pmax) (ref : Bool) :
    ∀ᶠ n : ℕ in atTop,∀ a∈Icc 0 Pmax,∀ j≥n,∀ l≥n,∀ r s : Bool,∀ T:ℝ,
    let A : ℝ→ℂ := fun x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
    (∫ x:ℝ,generalTerm n T (E α j r) (E α l s) A x)=
      oscFT A T+oscFT (cutError n (E α j r) (E α l s) A) T-
      oscFT (fun x=>omitC n x*A x) T := by
  obtain ⟨C,hC,H⟩:=local_bounds α hα
  obtain ⟨B,hB,HB⟩:=keepC_bound
  obtain ⟨B',hB',HB'⟩:=omittedC_bound
  let A : ℝ→ℝ→ℂ := fun a x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
  have hA (a:ℝ) : ContDiff ℝ 5 (A a) := by
    cases ref
    · exact (Wc_smooth a).of_le (by simp)
    · exact (reflected_smooth a (α-1/2) (by linarith)).of_le (by simp)
  have HAA : ∃ D>0,∀ a∈Icc 0 Pmax,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (A a) x‖≤D*Real.exp (-(Real.pi/2)*|x|) := by
    cases ref
    · exact Wc_common_uniform Pmax hmax
    · exact reflected_common_uniform Pmax (α-1/2) hmax (by linarith)
  obtain ⟨D,hD,HA⟩:=HAA
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn a ha j hj l hl r s T
  dsimp only
  let F:=A a
  have hF:=hA a
  have HF:=HA a ha
  change (∫ x:ℝ,generalTerm n T (E α j r) (E α l s) F x)=
      oscFT F T+oscFT (cutError n (E α j r) (E α l s) F) T-
      oscFT (fun x=>omitC n x*F x) T
  apply term_integral
  · exact (norm_integral_bound F 0 (Real.pi/2) D (by positivity) hD.le hF.continuous.aestronglyMeasurable
      (fun x=> by simpa [major] using HF x 0 (by norm_num))).1
  · have hs := cutError_smooth n hn (E α j r) (E α l s) F hF
      (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
    have J := norm_integral_bound (iteratedDeriv 0 (cutError n (E α j r) (E α l s) F))
      15 (Real.pi/2) (1024*(2*C+32*C^2)*B*D/(n:ℝ)^2) (by positivity) (by positivity)
      ((hs.continuous_iteratedDeriv 0 (by norm_num)).aestronglyMeasurable)
      (fun x=>cutError_jet B hB HB n hn (n:ℝ) C D (Real.pi/2) (by exact_mod_cast hn) hC.le hD.le
        (E α j r) (E α l s) F hF (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
        (fun x hx=>(Hn j hj r x hx).2) (fun x hx=>(Hn l hl s x hx).2) HF x 0 (by norm_num))
    simpa using J.1
  · have hs : ContDiff ℝ 5 (fun x=>omitC n x*F x) := (omitC_smooth n 5).mul hF
    have J := norm_integral_bound (iteratedDeriv 0 (fun x=>omitC n x*F x))
      (5+8*0) (Real.pi/2) (32*B'*D/(n:ℝ)^0) (by positivity) (by positivity)
      ((hs.continuous_iteratedDeriv 0 (by norm_num)).aestronglyMeasurable)
      (fun x=>omitted_jet B' D (Real.pi/2) hB' hD.le HB' F hF HF n 0 hn x 0 (by norm_num))
    simpa using J.1


#print axioms actual_term_integral_uniform
end Hilbert18UniformTermIntegral
